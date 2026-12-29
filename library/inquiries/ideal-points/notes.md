# Notes on "Somebody thinks of a place"

Written by Opus 5.6, 28 December 2026. Design `ideal-points`.

One idea carries the text: a point is a way to answer, a map that respects sums and products. The readings of this design are linked: values in fields, the interval found again among the ideals, fractions, and the gluing of spectra. The topology on the prime ideals is only touched.

## Sources

Opened on 28 December 2026. The papers of Keller, Kraus, Ax and Moh themselves were not opened.

| Sentence | Source |
|---|---|
| Keller 1939, Kraus 1884 | [Jacobian conjecture](https://en.wikipedia.org/wiki/Jacobian_conjecture) |
| Alpöge, July 2026, the map, its three points, the determinant, the help of a language model, the reason by the three factorisations | [Tao, A digestion of the Jacobian conjecture counterexample](https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/) |
| More than three letters; two letters open; Moh, degrees at most 100 | [Gao, arXiv 2608.00222](https://arxiv.org/abs/2608.00222), version of 4 November 2026 |
| Ax and Grothendieck, independently, in the 1960s | [Ax–Grothendieck theorem](https://en.wikipedia.org/wiki/Ax%E2%80%93Grothendieck_theorem) |

**This will date:** the passage on the Jacobian conjecture and "Still open". The counterexample is not taken from a refereed paper. Its determinant is calculated exactly in `check.mjs`: it is $-2$. So the sentence that the map is a counterexample does not hang on the source. Look again at the case of two letters before the text goes online.

Without a source: that scratched discs are read by polynomials (the treatise on zero tells it with sources).

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Answers are places | `ring.points.continuous` | there the maximal ideals on a closed interval; here the maps to the real numbers, on the whole line |
| Places are prime ideals | `ring.points.kernels` | the same |
| A square at every prime | `nt.reciprocity.local-global-square` | linked |
| The hole in the plane | `ring.content.inheritance` | linked for unique factorisation; the law itself has no entry that we found |
| No gap without a meeting | `logic.models.ax`, `logic.types.ax` | there by logic; here by places of a finitely generated ring |
| A field that is finitely generated as a ring is finite | `ring.comm.zariski` | linked for the finite dimension; the step to the whole numbers is proved here |
| Polynomials without a common zero | `ring.comm.weak-nullstellensatz` | linked |
| The adjugate | `lin.exterior.adjugate` | linked; the adjugate of the adjugate is proved here |

## On trust

Nothing. Moh's theorem and the counterexamples in more than three letters are told with who, when and source, and no argument leans on them.

## Checked, and not

`check.mjs` tests: the witnesses, the three lines, the trick for all numbers up to 1000, 60 random lies, the zeros on the map, all maps of the two last pieces on their clocks, the determinant of the map of July 2026 as a polynomial with whole coefficients, the points of the circle for six primes, the adjugate for 200 tables. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
