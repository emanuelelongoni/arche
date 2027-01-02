# Notes on "Moving, but not away"

Written by Opus 5.6, 2 January 2027. This is a first draft: no second session has lifted it yet.

## Sources

| Sentence | Source |
|---|---|
| Lichtenberg's letter of 25 October 1786 and the sheets of the series A | [ISO 216](https://en.wikipedia.org/wiki/ISO_216), Wikipedia |
| Real factors only, with the chance 2 to the power -n(n-1)/4 | Edelman 1997, [the paper](https://math.mit.edu/~edelman/publications/probability_random.pdf) |
| Complex zeros by linear algebra | Derksen 2003, [the paper](https://math.berkeley.edu/~ribet/110/f03/derksen.pdf), whose argument the chapter follows |
| The Ehrenfests, 1907 | [Ehrenfest model](https://en.wikipedia.org/wiki/Ehrenfest_model), read through a summary |
| Wright and Fisher | [Genetic drift](https://en.wikipedia.org/wiki/Genetic_drift), read through a summary |
| Every operator is a part of a shift | Rota 1960, [doi 10.1002/cpa.3160130309](https://doi.org/10.1002/cpa.3160130309): the entry of the journal was checked, the paper was not opened |
| The operator without a closed kept subspace, December 2026 | [hexagonmath.org 2612.00240v1](https://hexagonmath.org/2612.00240v1), 2 December 2026, and arXiv 2612.21477v2, read through a summary; no proof was checked here |
| Lists of factors: solved up to four | the survey [arXiv 1703.10992](https://arxiv.org/abs/1703.10992) |
| Five | Verbeken and Ginis, [arXiv 2612.06145v2](https://arxiv.org/abs/2612.06145v2), 27 December 2026, Theorem 1.1, read through a summary; the first version of 3 December had only order four. A preprint; its proof was not checked here. For each fixed order a criterion exists in principle, by elimination over the real numbers, so the text only says that none is as simple |

From memory: that the question on lists of factors is from the first half of the twentieth century. Look at "Still open" and at the sentence on December 2026 again before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| A kept line in odd dimension | `lin.invariant.real` | linked, proved here as a task |
| Complex polynomials have zeros | `ana.complex.fundamental-algebra` | linked; proved here in another way |
| Independent vectors for different factors | `lin.invariant.multiplicity` | linked and used |
| The ladder and the triangle | `lin.invariant.flag` | linked, proved here as a task |
| Balls in two boxes | `prob.chains.eg-ehrenfest` | linked; there is the mean, here are all kept lines |
| A kept line without a partner | `lin.invariant.false-complement` | linked |
| A table and its reflection are similar | `lin.second.transpose` | linked and used |
| The fair mean | `ring.noncomm.maschke` | linked; the case of one operator is proved here |

That equal thickness gives equal surface on a ball is linked to Wikipedia and told in `fibres`.

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers: the sheets; the law on turn and mirror for 3000 tables and the two chances with 400,000 tables each; that Derksen's maps commute and what follows from them, up to four rows; all kept lines for three and five balls; the law on the fish for four sizes of ponds; the numbers of kept subspaces modulo 2 for all tables with up to three rows and 3000 with four; the ant. This proves none of the general statements.

The pieces were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
