# Notes on "What can be paid"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| Kakeya 1914, his belief, the three kinds, Guthrie and Nymann, no general way to tell | [arXiv 2512.17285](https://arxiv.org/abs/2512.17285), first pages. It names Mendes and Oliveira for the likeness of all mixtures |
| The purse 3/4, 2/4, …, the stretch from 2/3 to 1, the year 1988 | [arXiv 2405.16576](https://arxiv.org/abs/2405.16576). The proof here is our own wording |
| Graham on squares | quoted in [arXiv 2109.12217](https://arxiv.org/abs/2109.12217), found by a search in its text. His paper was not opened |
| Random signs, the border, 1/√n | [Three-series theorem](https://en.wikipedia.org/wiki/Kolmogorov%27s_three-series_theorem) |
| Random signs with a fixed factor: Erdős 1939, Solomyak | [arXiv 2612.39357](https://arxiv.org/abs/2612.39357), introduction. The years are from search results. The result of October 2026 is number 153 of the catalogue of OpenAI, read there and not in the paper |
| Lévy 1905, Steinitz 1913, Riemann | [Riemann series theorem](https://en.wikipedia.org/wiki/Riemann_series_theorem) |
| The plane needs √5/2, Bergström 1931 | [arXiv 2505.09465](https://arxiv.org/abs/2505.09465) |
| The bound of the order √d | number 97 of the [catalogue of OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md), a preprint of September 2026. No independent judgement was found |
| Dvoretzky and Rogers 1950 | [Unconditional convergence](https://en.wikipedia.org/wiki/Unconditional_convergence), found by a search |
| The sum of n/p(n) with signs | [arXiv 2308.07205](https://arxiv.org/abs/2308.07205), and [a preprint of 1 December 2026](https://zenodo.org/records/24732143) that calls the question open |
| The sum of 1/(n! − 1) | [Tao 2024](https://terrytao.wordpress.com/2024/11/27/on-several-irrationality-problems-for-ahmes-series/). A search in December 2026 found no answer |

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| The total of 1/n is endless, also over the primes | `ana.series.harmonic`, `nt.primes.reciprocals` | Used |
| The total of the squares | `ana.series.basel` | Used |
| Signs at random | `prob.limits.random-signs` | Only the direction with a finite sum. The other direction is told with a source |
| Few sums in a short stretch | `comb.order.littlewood-offord`, `comb.order.sperner` | Proved here from Sperner's theorem |
| Two kinds of sums | `ana.series.rearrangement`, `ana.second-proofs.rearrangement` | The second is told in words |
| Short arrows in a good order | `ana.second-proofs.steinitz-lemma` | Proved here for the plane |
| A point, a line, a plane | `ana.second-proofs.levy-steinitz` | Linked |
| A sum without order | `top.filters.unordered-sums` | Linked, its countable part proved |
| The number γ | `ana.integral.integral-test` | Used |
| p gifts and q returns | the exercise `x.ana.second-proofs.p-and-q-signs` | It is listed as a claim here too |

What no atom was found to hold is in `mathematics.yaml`. The older short page asks which orders are harmless, which sets of numbers are small, and for a method of one's own. Nothing of this is answered here.

## On trust

Nothing.

## Sentences that date

"Still open", the bound of the order √d, and the end of "A golden purse".

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. The pieces were used by a script and looked at in Chromium at 1280 and 390 pixels. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently. Safari, Firefox and a real phone were not tried.
