# Notes on "The word in the middle"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026. Encyclopaedia articles and blogs are not original sources. The papers of Evans, Knuth, Austin, Kisielewicz, Laver, Dougherty and Wilkie were not opened. Hu's preprint was opened on 2 January 2027, the abstract and Theorems A and B.

| Sentence | Source |
|---|---|
| Central groupoids: Evans in the 1960s, Knuth soon after | [arXiv math/0407070](https://arxiv.org/abs/math/0407070) |
| Kirkman 1847 | [Steiner system](https://en.wikipedia.org/wiki/Steiner_system) |
| 4694 laws, 22 028 942 questions | [arXiv 2512.07087](https://arxiv.org/abs/2512.07087) |
| Austin's law, Kisielewicz' law and its infinite table | [Blueprint of the project on equational theories](https://teorth.github.io/equational_theories/blueprint/infinite-model-chapter.html) |
| No method finds the laws with a finite table | McKenzie 1975, abstract in the Journal of Symbolic Logic |
| The last pair of laws for finite tables, 377 elements, found with artificial intelligence | [The Higher Geometer, 8 December 2026](https://thehighergeometer.wordpress.com/2026/12/08/finite-case-equational-theories-project-complete/) |
| 105 elements | [Table of counterexamples](https://eq677.icarm.cloud/counterexamples), as of 28 December 2026. One table of this size was downloaded and calculated through: the first law holds for all 11 025 pairs, the second fails for 24 elements |
| Reidemeister 1926, Alexander and Briggs 1927 | [Reidemeister move](https://en.wikipedia.org/wiki/Reidemeister_move) |
| Laver tables, powers of 2, periods | [Laver table](https://en.wikipedia.org/wiki/Laver_table) |
| Growth from a very large set, Dougherty's bound, Hu's announcement | [Baez, 20 December 2026](https://johncarlosbaez.wordpress.com/2026/12/20/shelves-and-the-infinite-2/) |
| Hu: not provable from the usual axioms, if these are consistent | [hexagon 2612.03816](https://hexagonmath.org/pdf/2612.03816v1), Theorem A: unboundedness implies, in Peano arithmetic, the consistency of a theory that contains ZFC. So if ZFC proved it, ZFC would prove its own consistency. The abstract says more: not even ZFC with an n-huge cardinal for each n proves it, if that theory is consistent |
| Wilkie 1981 | [Tarski's high school algebra problem](https://en.wikipedia.org/wiki/Tarski%27s_high_school_algebra_problem) |
| 59 elements in 1985, twelve elements, no finite list (1990) | Burris and Yeats, "The saga of the high school identities" |
| None with eleven or fewer | [arXiv 2608.08421](https://arxiv.org/abs/2608.08421) |
| Recognising the finite worlds is open | [arXiv 2609.16922](https://arxiv.org/abs/2609.16922) |

**Look again before this goes online:** Hu's announcement; the smallest table for the last pair of laws, which fell from 377 to 105 in three weeks; all of "Still open".

## On trust

Nothing in the main line. Told as history, with nothing resting on it: Kirkman's theorem (the library proves it), McKenzie's theorem, that Reidemeister's moves are enough, Laver's theorems, Wilkie's and Gurevič's theorems. The clover leaf is proved here to be unchangeable by the moves; that this speaks of ropes in space rests on Reidemeister, and the text says so.

One remark is told without a proof: that some knots look like a circle to all tables of remainders. The ropes with 3 times 5 twists round a ring are examples (determinant 1). Nothing rests on it.

## Theorems

Entries of the library that lie beside the text, on `claude/inquiry-uniform-fibres`: `comb.designs.steiner`, `alg.laws.derivation`, `alg.laws.preserved`, `grp.actions.cauchy`. All other claims stand in `mathematics.yaml` as open.

## Neighbours

The older assignments on laws ask about sixteen gates, about laws that repeat, and about subtraction alone. None of them is answered here.

## Checked, and not

`check.mjs` tests by calculation: all tables of two and three things and the twelve of four; words of letters; companies; the tetrahedron and that nothing smaller does; the infinite table for small numbers; the three moves; the ropes with up to 13 crossings; Laver's tables up to 32; the world of twelve things, with all laws and all 144 pairs; the four problems. It proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels. A script brought every piece to its goal and to a failure at both widths, and the pictures were looked at. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody has reviewed the mathematics independently.
