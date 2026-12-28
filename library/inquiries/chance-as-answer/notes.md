# Notes on "Seventy per cent"

Written by Opus 5.6, 28 December 2026. Design: `chance-as-answer` (on PR 1716).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Brier 1950, weather forecasts | [Brier score](https://en.wikipedia.org/wiki/Brier_score) | page |
| Doll and Hill 1950, a large study, confirmed by later studies that followed people | [Case–control study](https://en.wikipedia.org/wiki/Case%E2%80%93control_study) | page |
| Kidney stones | [Simpson's paradox](https://en.wikipedia.org/wiki/Simpson%27s_paradox) | the numbers, on the page |
| Zermelo 1928, chess tournaments; Bradley and Terry 1952 did not cite him; Elo's system in use by the World Chess Federation since the early 1970s | [M. Glickman, introductory note to Zermelo's paper](https://www.glicko.net/research/preface-z28.pdf) | the first pages. Others give 1929 as the year of the paper |
| 400 points for a factor 10 | [Bradley–Terry model](https://en.wikipedia.org/wiki/Bradley%E2%80%93Terry_model) | page |
| Foster and Vohra; $T^{2/3}$ for more than two decades; $0.662942288$ | [Dai and Fishelson, 2610.07623](https://arxiv.org/abs/2610.07623) | introduction, version 2 of October 2026. A preprint. Look again before the text goes online |
| At least $T^{0.528}$ | [Qiao and Valiant, 2012.03454](https://arxiv.org/abs/2012.03454) | abstract. Improved since, see the next line |
| Between $0.5548$ and $0.6558$ | [Chen, 2612.20611](https://arxiv.org/abs/2612.20611) | abstract, Corollary 6 ($0.655738$) and Theorem 14, version 1 of December 2026, through an extract of the page. A preprint, its numerical certificates not replayed. Look again before the text goes online |

The town, the dust, the pupils, the lamps and the forecasters are made up, and the text says so of the dust.

The proof of the law "Calibrated against everything" is in the spirit of later short proofs of the theorem of Foster and Vohra; it was worked out here and claims nothing about priority.

## Theorems

The statements of the atoms on PR 1716 (branch `claude/project-thread-lxtq30`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| Odds are multiplied | `prob.statistics.bayes` | the case of two sources, written in odds |
| The study changes only the constant | `prob.families.two-classes` (b) | the case of a sign with two values |
| Half are ill, two sources of a line | `prob.families.two-classes` (a) | two normal laws with the variance 1 |
| When there is a best curve, the two equations | `prob.families.logistic` (a), (b) | one variable and a constant |
| Slope 47 or 212 | `prob.families.false-clear-cut` | the same |
| One hill | `prob.families.derivatives` | the atom has any measure and says nothing about existence; the text has finitely many observations and says when a top exists |
| Lamps that still burn | `x.prob.families.lamps` | other numbers |

Everything else that no atom holds is in `mathematics.yaml`.

Nothing is marked *On trust*. Quoted without proof is only what stands under "Still open" and the history.

Left to others on purpose: betting, codes and the rule of Laplace (`entropy`), tests and samples (`statistics`), least squares (`straight-line`).

## Checked, and not

`check.mjs` tests the shares of the three forecasters, the honest charges on a grid, the umbrellas, the tables, the law on the best curve for all answers of five and of eight pupils, the law on strengths for all 1024 tournaments of five players, the three dice, and the forecaster with the coin against five kinds of weather. Simulations agree with the bounds and prove nothing.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.

On 28 December 2026 the questions under "Still open" were compared with the results listed in the [catalogue of 764 preprints](https://github.com/openai/math/blob/main/CONTENTS.md). None of them settles one of these questions.
