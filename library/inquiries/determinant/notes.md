# Notes on "Twice the same is nothing"

Written by Opus 5.6, 27 December 2026. Design: `determinant`.

## Sources

Opened on 27 December 2026. The papers of Lindström, Gessel and Viennot, Kirchhoff, Sylvester, Borchardt, Valiant and Grenet were not opened. What is said of them comes from the texts named here.

| Sentence | Source |
|---|---|
| Newton's proof of the law of areas, first theorem of the *Principia*, a triangle between parallel lines | [Principia, translated by Motte, Book I, Section II, Proposition I](https://en.wikisource.org/wiki/The_Mathematical_Principles_of_Natural_Philosophy_(1846)/BookI-II). His jerks are kicks towards the centre at the end of equal times, as here. |
| Lindström 1973 in a paper on something else (matroids); found again by Gessel and Viennot | [Krattenthaler, Determinants of (generalised) Catalan numbers](https://arxiv.org/abs/0709.3044), with the reference to Bull. London Math. Soc. 5 |
| Kirchhoff 1847, and that he did not count trees himself | [Review in Croatica Chemica Acta](https://hrcak.srce.hr/file/255139) |
| $n^{n-2}$: Sylvester before Cayley, a proof in another form by Borchardt | [Duval, Klivans and Martin, Simplicial and Cellular Trees](https://arxiv.org/abs/1506.06819) |
| 668 open for about twenty years, announced in August 2026, now 2396 | [Survey of October 2026](https://arxiv.org/html/2610.27175v2); [Epoch AI](https://epoch.ai/frontiermath/open-problems/hadamard) marks the problem as provisionally solved |
| The permanent as a determinant: size $2^n - 1$ (Grenet), exactly 7 for three rows (Alper, Bogart, Velasco), Valiant's conjecture | [The determinantal complexity of the 4×4 permanent](https://arxiv.org/abs/2611.06658), introduction |
| No fast method for the permanent is known (On trust) | [Computing the permanent](https://en.wikipedia.org/wiki/Computing_the_permanent) |
| Valiant's conjecture, a preprint of November 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf) and [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/379.md), abstract and scope read on 28 December 2026. Its bound for circuits gives the one for tables, because a determinant has small circuits. **This will date** |

Without a source: that the law of areas is one of Kepler's laws, and the names of Cramer, Cauchy and Binet, and Hadamard for their theorems. The bound for the largest box is not given a name.

The sentence about 2396 grows old. Look at it again before this goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. "Same" means: the statement was read beside ours by the writer. No certificate was compared.

| Here | Atom | Compared |
|---|---|---|
| Two rules and one formula | `lin.volume.plane` | same, there over any field |
| What we call a volume; There is only one volume | `lin.volume.volume`, `lin.exterior.characterised` | same, there over any commutative ring |
| An exchange changes the sign | `lin.volume.exchange`, part (b) | same |
| Different numbers of basis arrows (`toomany`) | `lin.volume.size`, part (c) | same |
| One factor, for parallelograms; the product rule | `lin.volume.scaling` | same |
| One factor, for all figures | none looked for | our proof by small squares is short |
| The trace (`flow`) | `lin.volume.trace`; for the cloud `ana.ode.determinant` | first same; the second says $\det e^A = e^{\operatorname{tr}A}$, from which the law for the cloud follows |
| The right side in the place of a column; When a table can be undone | `lin.volume.invertible` | (a) and (b) are the same |
| Area counts kinds | `grp.abelian.index-is-determinant`, part 1 | same; our proof by tiles is another one |
| The empty pyramid | `geo.lattice-polytopes.reeve` | same |
| Families that do not meet | **no atom found**; a special case is used in `comb.paths.hankel.proof-by-disjoint-paths` | |
| Piles of boxes | `comb.paths.macmahon` counts the same piles by a product, not by a determinant | both give $980$ for three by three by three |
| Cauchy and Binet | `lin.exterior.cauchy-binet` | same |
| Pythagoras for volumes | none found | |
| The number of trees; $n^{n-2}$ | `comb.graphs.matrix-tree`, `comb.graphs.cayley` | same; there with weights |
| A curve through given points | `lin.exterior.vandermonde` | same |
| Nested arches | `comb.paths.hankel` | same, first half |
| The largest box | `comb.algebraic.hadamard`, part (a), for the multiple of 4 | the bound itself: no atom looked for |
| The walker's sum; equal areas under kicks; the empty triangle; three neighbours | none found by name | |

## On trust

Nothing.

Told as news or knowledge from outside, without the mark: No fast method for the permanent, and the preprint on Valiant's conjecture.

## Checked, and not

`check.mjs` tests by numbers: the walker's sum and the count of each crumb, the areas under kicks, the strings and their crossings up to six strings, the rules of the determinant, the kinds of dots, the pairs of ways ($175$, and the exchange of tails as a pairing), all $980$ piles with their lines, Cauchy and Binet, the trees of the net, the counterexamples, and the four problems. Each piece was used by a script at 1280 and 390 pixels, and every chapter was opened with all answers unfolded, in Chromium only.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
