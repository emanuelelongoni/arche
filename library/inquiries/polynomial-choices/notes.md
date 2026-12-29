# Notes on "Two questions are enough"

Written by Opus 5.6, 28 December 2026. Design `polynomial-choices`.

The readings of this design say what may stand for the letter, when values decide, and what may stand for the exponents. They are linked and not retold. The text asks what one can do with a polynomial once one puts something unusual in: a large number, a number found by chance, a thing whose powers run in a circle, another polynomial.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| The name of Kronecker | [Kronecker substitution](https://en.wikipedia.org/wiki/Kronecker_substitution) |
| Karatsuba 1960, Kolmogorov's seminar | [Karatsuba algorithm](https://en.wikipedia.org/wiki/Karatsuba_algorithm) |
| Circles of four and five: Morton; Flynn, Poonen and Schaefer | [Flynn, Poonen, Schaefer, Cycles of quadratic polynomials and rational points on a genus 2 curve](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf), and the abstract of Stoll |
| A circle of six, only under the conjecture of Birch and Swinnerton-Dyer | [Stoll, arXiv 0803.2836](https://arxiv.org/abs/0803.2836) |
| Kakeya 1917, Besicovitch, Wolff 1999, Dvir 2008 | [Kakeya set](https://en.wikipedia.org/wiki/Kakeya_set) |
| Dvir's first form was a little weaker; Alon and Tao saw how to improve it | [Dvir, arXiv 0803.2336](https://arxiv.org/abs/0803.2336) |
| Pellegrino 1970; 45 and 112; Croot, Lev and Pach, Ellenberg and Gijswijt 2016; more than 2.22 to the n | [Cap set](https://en.wikipedia.org/wiki/Cap_set) |

**This will date:** both passages of "Still open". For seven properties there are examples with 236 cards, and unreviewed work of December 2026 lowers the upper bound (284, and less under assumptions). For the circle of six a search on 28 December 2026 found no proof without the conjecture.

From memory: that people have worked for decades on fast multiplication of whole numbers.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| The value at pi | `nt.transc.values` | linked |
| Zeros are rare | `comb.algebraic.few-zeros` | the same; the case of two letters is proved here |
| Values at m places can be prescribed | `ring.interpolation.lagrange` | linked |
| The polynomials behind the powers | `ana.approx.chebyshev`, `nt.second-proofs.chebyshev-points` | there with the cosine; here from the reciprocal, with whole coefficients |
| Lines in every direction | `comb.algebraic.kakeya` | the same, proved here in three steps |
| Cards without a set | `comb.algebraic.cap-set` | linked, not proved here |
| No circle of three; only two families; dice and remainders | none that we found | proved here |

## On trust

Nothing. Pellegrino's theorem, the numbers for five and six properties, and the theorems on circles of four, five and six are told with who, when and source, and no argument leans on them. One piece says that more than 20 cards are impossible, which is Pellegrino's theorem.

## Checked, and not

`check.mjs` tests: the two questions for each hidden polynomial, all squares of the piece with long numbers, the fractions by exact division, 600 changed lines, the prime with thirteen digits, the dice for up to eight throws, the subsets for 3, 5 and 7, all polynomials of degree at most three with coefficients from -4 to 4 for circles of whole numbers, all positions of the sliders for the two families, the smallest set on the plane with 25 points, all 1080 sets, the twenty cards. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
