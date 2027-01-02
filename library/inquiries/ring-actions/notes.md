# Notes on "A ring at work"

Written by Opus 5.6, 2 January 2027. Design `ring-actions`. This is a first draft in the sense of docs/quality: no second session has lifted it yet.

The four readings of this design tell what a module is, what one element generates, when there is a basis, and the hotel. The text does not repeat them. It asks where a given ring can be at work, and what it can and cannot do there.

## Sources

Opened on 29 December 2026 and 2 January 2027.

| Sentence | Source |
|---|---|
| Whist tournaments: E. H. Moore 1896; they exist exactly for 0 and 1 modulo 4, known since the 1970s; those on a clock far from settled | [Chang, Costa, Feng, Wang, Partitionable sets](https://arxiv.org/abs/1911.07189), introduction and section 2.1 |
| Enflo and Read, operators without closed invariant subspaces on other spaces; the counterexample on Hilbert space of December 2026 and its formal proof | [Tao, A motivated explanation](https://arxiv.org/abs/2612.21477), version 2 of 18 December 2026, introduction and section 4. A detailed proof by C. Badea is at hexagonmath.org/2612.00458v1, seen through a summary only |
| Leavitt 1962 | [The module type of a ring, Trans. AMS 103](https://www.ams.org/journals/tran/1962-103-01/S0002-9947-1962-0132764-X), title and year; that he found rings of each module type is said in [Abrams, Ánh, Pardo](https://arxiv.org/abs/math/0612552) |
| Dixmier 1968, the Jacobian conjecture, the announcement of 2024 | [Dixmier conjecture](https://en.wikipedia.org/wiki/Dixmier_conjecture) and arXiv 2410.06959, 2610.33919 |
| Jacobson and the density theorem; Alexander's polynomial; Burnside's theorem | usual names, as in the entries |

**This will date:** the section "One button" and "Still open". Look again for the status of Dixmier's question for one pair (Zheglov, arXiv 2410.06959) and of the operator of December 2026.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| The size of the part of a finite abelian group killed by powers of p | `grp.abelian.primary-decomposition-finite-components` | linked |
| A square root of -1 modulo p | `nt.reciprocity.minus-one` | linked |
| Which numbers are sums of two squares | `nt.q-series.two-squares` | linked; Jacobi's count, from which it follows. No argument leans on it |
| Matrices that keep no subspace | `ring.noncomm.burnside` | linked; over algebraically closed fields, any finite dimension. The law for two by two matrices over any field is proved here |
| Any finite task | `ring.noncomm.density` | linked; the law here is the case of the polynomials, with the try `commuting` for its condition |
| An onto square matrix is one to one | `lin.exterior.surjective-injective` | linked |
| Colourings do not depend on the drawing | `top.knots.alexander` (a) | linked; the convention for the crossings is the same |
| The same knot by p-colourings | `x.top.knots.figure-eight`, `top.knots.trefoil` | there t = -1 |
| One is as good as two | `mod.first.eg-no-rank` | there the linear maps of a space; here three and never two, with a proof by counting |
| Root of -1 as a move | `x.mod.first.quarter-turn` | there the structures on Z/3, Z/5 and pairs; here sizes of all groups |

## On trust

Nothing.

## Checked, and not

`check.mjs` tests: the tables for several clocks; the sizes of the groups with a quarter turn for all abelian groups with at most two cyclic factors up to 50 elements; the grids; the law on two by two matrices for all pairs modulo 2 and many modulo 3; the count of words for short words, and products against the work on a word; the knots, whose crossings are computed from the curves that are drawn; the groups of three. The pieces were used by a script at 1280 and 390 pixels, brought to their goals and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
