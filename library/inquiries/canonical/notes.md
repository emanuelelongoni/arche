# Notes on "The same move"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Search" means that the sentence was read in the extract of a search, and the original was not opened.

| Sentence | Source |
|---|---|
| A bounded linear move of the Hilbert space that takes no closed linear subspace into itself, except $0$ and everything, with a proof checked by a computer | [README of the paper and its Lean proof](https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces), opened; the date from Wikipedia, "Invariant subspace problem". The Lean proof was not built here. |
| Tao's explanation, 14 December 2026 | [arXiv 2612.21477](https://arxiv.org/abs/2612.21477), title and author; the date from Wikipedia |
| No Wall prime below $2^{64}$ | MathWorld, "Wall-Sun-Sun Prime", search: search by PrimeGrid finished in December 2022, none known in October 2026 |

Added on 29 December 2026, after a review by GPT-6.3 Astra:

| Sentence | Source |
|---|---|
| Whether two integer matrices are similar over the integers can be decided: Sarkisyan 1979, Grunewald 1980 | R. A. Sarkisyan, "Conjugacy problem for sets of integral matrices", Mat. Zametki 25 (1979), 811–824, [doi 10.1007/BF01230982](https://doi.org/10.1007/BF01230982); F. J. Grunewald, "Solution of the conjugacy problem in certain arithmetic groups", in Word Problems II (1980), 101–139; search. The first name of Sarkisyan was not found, so the text gives the initials. |
| The full $p + 1$ steps, under the generalised Riemann hypothesis | H. Roskam, "A quadratic analogue of Artin's conjecture on primitive roots", J. Number Theory 81 (2000), 93–109, abstract by search: the primes modulo which a fundamental unit of a real quadratic field has maximal order have a positive density. His paper of 2002, [JTNB 14, 287–324](https://www.numdam.org/item/JTNB_2002__14_1_287_0/), was opened and refers to the first one for this. |

How the $p + 1$ steps follow. Let $\varepsilon = \frac{1 + \sqrt5}2$. Its norm is $-1$, and the cat is multiplication by $\varepsilon^2$. If $5$ is not a square modulo $p$, then $\varepsilon^{p+1} = -1$. So the order of $\varepsilon$ divides $2(p + 1)$, it does not divide $p + 1$, and $\varepsilon^2$ has the order $p + 1$ exactly if $\varepsilon$ has the greatest possible order $2(p + 1)$. Only an odd prime $l$ that divides $p + 1$ can prevent this. It is never $5$, since $p$ is $2$ or $3$ modulo $5$. For the other $l$ one expects $l \mid p + 1$ for one prime in $l - 1$, and then a loss for one in $l$. This gives the share $\frac12\prod_{l \ne 2, 5}\left(1 - \frac1{l(l-1)}\right) = \frac{20}{19}A = 0.3936\ldots$ with Artin's constant $A$. A count over the $33\,856$ primes from $11$ to $400\,000$ gave $0.3947$. This calculation of the share is by Opus 5.6, and nobody else has checked it. The abstract does not name the inert primes apart.

From memory, without a source that was opened: Arnold and the cat; Jordan 1870; Fine and Herstein 1958; Leinster's common proof; Wall 1960; Dyson and Falk 1992 with the bound $3N$. Look at these again, and at "Still open", before the text goes online.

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
