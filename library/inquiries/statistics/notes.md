# Notes on "Four tickets"

Written by Opus 5.6, 28 December 2026. Design: `statistics` (on PR 1716).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| June 1941: statistical estimate 244, intelligence 1550, German records 271; the numbers were mostly those of gearboxes | [German tank problem](https://en.wikipedia.org/wiki/German_tank_problem) | page |
| Ville 1939 | [Ville's inequality](https://en.wikipedia.org/wiki/Ville%27s_inequality) | page |
| Muriel Bristol, Fisher, eight cups, $\frac1{70}$ | [Lady tasting tea](https://en.wikipedia.org/wiki/Lady_tasting_tea) | page. That she succeeded is reported at second hand, so the text does not say it |
| Warner 1965 | [Randomized response](https://en.wikipedia.org/wiki/Randomized_response) | page. The design with two coins in the text is a later variant, so the text says "the first method of this kind" of Warner only |
| Bahadur and Savage 1956 | [The nonexistence of certain statistical procedures in nonparametric problems](https://repository.ias.ac.in/27021) | the record of the paper and descriptions by others; the paper itself was not opened. The text says "theorems of this kind" |
| Feige's conjecture, proof of July 2026, the question for other $\delta$ | [Nie and Wei, 2607.24528](https://arxiv.org/abs/2607.24528) | abstract and introduction. A preprint. A second proof by others is in 2607.23980 (not opened). Look again before the text goes online |
| The sharp bound for every $\delta > 0$ | [Ling, 2608.18392](https://arxiv.org/abs/2608.18392) | Corollary 1.3 of version 2, 13 November 2026. A preprint, its proof not checked here; no formal version is mentioned there. That the two examples have the stated chances is calculated here. Look again before the text goes online |
| Hidden groups: no quick method below $\sqrt n$ is known, widely believed | [Kunisky and Mao, 2609.24780](https://arxiv.org/abs/2609.24780) | abstract, September 2026. Look again before the text goes online |
| Rao and Blackwell, Neyman and Pearson, Bayes, de Finetti | names only | as in the atoms |

## Theorems

The statements of the atoms on PR 1716 (branch `claude/project-thread-lxtq30`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| The largest ticket is sufficient; averaging "twice the average" | `x.prob.evidence.numbered-tickets` | the same box; the text also proves the mean of $M$ by gaps |
| Average over what does not matter | `prob.statistics.rao-blackwell` | the same for finitely many values |
| The only rule, the smaller rule, the telephone | no atom | |
| The best test | `prob.statistics.neyman-pearson` (a) | finite case, sets in place of tests |
| A thousand ideas | `prob.evidence.false-p-value` | another table |
| Over the bar surely | `prob.evidence.looking` (a) | the text proves the case of a coin with $c = 2$, without the central limit theorem |
| The fortune in a fair game | `prob.evidence.looking` (b) | the text is more general (any fair bets) |
| Two plans | `x.prob.evidence.two-plans` | the same numbers |
| The learner | no atom | the same product as in the inquiry `entropy`, there as a length of words |
| Tests make a list | `prob.evidence.duality` (a) | the same |
| Nothing seen in $n$ cases | `prob.evidence.eg-nothing-happened` | the same |
| The rule of Bayes | `prob.statistics.bayes` | finitely many sources |
| The duel, the truth overtakes | `prob.statistics.affinity`, `prob.statistics.bayes-consistent` | the case of finitely many letters |
| The urn and the coin with a secret | no atom | |
| de Finetti (linked in the text; both proofs have certificates) | `prob.statistics.de-finetti` | the same, in words |
| The whole staircase at once | `prob.statistics.glivenko` | the atom has the limit, the text a bound for each $n$ |
| No bound for the mean | no atom | |
| Fish, bet on a mean | no atom | |

Nothing is marked *On trust*. Quoted without proof: that the bar $1.96\sqrt n$ is passed with a chance of about $5\%$ for a single large $n$, and what stands under "Still open".

Left to others on purpose: least squares and lines (`straight-line`), chances as answers (`chance-as-answer`), averages (`averages-settle`), bits (`entropy`).

## Checked, and not

`check.mjs` goes through all draws from small boxes (means, gaps, errors, averaging), all $2^{11}$ choices of totals, all rows of a few tosses, all rows and columns of the table of boxes, all rows of six from the urn, and tests the rest by numbers or simulation. Simulations agree within the usual errors and prove nothing.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.

On 28 December 2026 the questions under "Still open" were compared with the results listed in the [catalogue of 764 preprints](https://github.com/openai/math/blob/main/CONTENTS.md). None of them settles one of these questions.
