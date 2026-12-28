# Notes on "Two stones"

Written by Opus 5.6, 28 December 2026. Design: `straight-line` (on PR 1716).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Herschel 1850, Maxwell 1860 | [Maxwell's theorem](https://en.wikipedia.org/wiki/Maxwell%27s_theorem) | page |
| Gosset, a brewery, few samples, 1908, "Student" | [Student's t-distribution](https://en.wikipedia.org/wiki/Student%27s_t-distribution) | page. Others (Helmert and Lüroth, 1876) had the law earlier, so the text says "published" and not "found" |
| Stein 1956, James and Stein 1961 | [James–Stein estimator](https://en.wikipedia.org/wiki/James%E2%80%93Stein_estimator) | page |
| Hadamard tables: 668, twelve new sizes below 2000, August 2026, checked by others | [Egan, Kotsireas, London, Ó Catháin, 2610.27175](https://arxiv.org/abs/2610.27175) | abstract of v3, December 2026. A preprint |
| Largest determinant: 23 is the smallest open size, a proposed solution since December 2026 | [Hadamard's maximal determinant problem](https://en.wikipedia.org/wiki/Hadamard%27s_maximal_determinant_problem) | page. Look again before the text goes online |
| Gauss and Markov, least squares | names only | as in the atom |

The triangle, the hills, the cat and the bridge are made up. The interval from one single measurement is known in the literature (for example Abbott and Rosenblatt, arXiv 1702.05545, seen in a search only); the bound and the proof in the text are our own and claim nothing about priority.

## Theorems

The statements of the atoms on PR 1716 (branch `claude/project-thread-lxtq30`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| Four stones | `x.prob.line.four-weighings` | the same plan |
| The shortest list | `prob.line.gauss-markov` | the same, told with lists of weights |
| Unequal instruments | `x.prob.line.unequal-instruments` | other numbers |
| What sticks out | `prob.line.residual` | the same |
| The shadow and what sticks out are independent for normal errors | `prob.line.split` | the text gives the reason (turn the axes) in one paragraph |
| Student's factors 4.3 and 2.23 | `prob.line.student` | the text proves the case of two measurements only and quotes the two numbers |
| Old points and new points | `prob.line.new-data` | the text allows a model that is not true |
| The average is best for normal errors | `prob.line.normal-best` | the case of one column. The entry has a certificate, but it is not in this branch yet, so the text proves its case itself, in another way (try nobetter) |
| Shrink them together | no atom | |

Everything else that no atom holds is in `mathematics.yaml`.

Nothing is marked *On trust*. Quoted without proof: the factors 4.3, 2.23 and 1.96, the share 0.64 (that is $2/\pi$) for the middle result, and what stands under "Still open".

Left to others on purpose: chances of classes and the logistic curve (`chance-as-answer`), samples and tests (`statistics`), nearest points and normal equations (`nearest`), averages without a mean (`averages-settle`).

## Checked, and not

`check.mjs` tests the errors of all plans in the text, the bound for random plans, that no three columns of signs are perpendicular for the sizes 3, 5, 6 and 7, the shortest lists, the laws on old and new points, the intervals from one, two and three measurements, shrinking to 0 and to the average, the middle of the extremes, the rows ABBA and ABBABAAB among all rows, and the tournament, partly by simulation. Simulations agree within the usual errors and prove nothing.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.

On 28 December 2026 the questions under "Still open" were compared with the results listed in the [catalogue of 764 preprints](https://github.com/openai/math/blob/main/CONTENTS.md). None of them settles one of these questions.
