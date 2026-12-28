# Notes on "The same move"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Search" means that the sentence was read in the extract of a search, and the original was not opened.

| Sentence | Source |
|---|---|
| A bounded move of the Hilbert space that takes no closed part to itself, with a proof checked by a computer | [README of the paper and its Lean proof](https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces), opened; the date from Wikipedia, "Invariant subspace problem". The Lean proof was not built here. |
| Tao's explanation, 14 December 2026 | [arXiv 2612.21477](https://arxiv.org/abs/2612.21477), title and author; the date from Wikipedia |
| No Wall prime below $2^{64}$ | MathWorld, "Wall-Sun-Sun Prime", search: search by PrimeGrid finished in December 2022, none known in October 2026 |

From memory, without a source that was opened: Arnold and the cat; Jordan 1870; Fine and Herstein 1958; Leinster's common proof; Grunewald and Sarkisyan about 1980; Wall 1960; Dyson and Falk 1992 with the bound $3N$; that the full $p + 1$ steps are known to occur for infinitely many primes only under the generalised Riemann hypothesis (Roskam, about 2000). Look at these again, and at "Still open", before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| Chains of a nilpotent move | `lin.operator.nilpotent-form`, `lin.operator.chain-lengths` | same; the second one linked |
| An invertible complex move has a half | `lin.operator.square-root` | linked |
| Number of trees | `comb.graphs.cayley` | linked, here another way to it |

The chapter on chains tells of the portrait over the complex numbers (Jordan) as history and proves only the nilpotent case. The readings of the design are on the working branch and not on this one, so the text does not name them. The tasks that use other sources: Brauer's lemma on permutation matrices, and the pair that contains every list ("wild").

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces, the return of the picture for all sizes below 200 and the bounds for the primes below 120, the times modulo $p^2$ for $p < 40$, all maps of up to six points, the nilpotent tables for four small cases, the classes of tables with two rows modulo 2 and 3, the pairs of chains, and the shuffle of 52 cards. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
