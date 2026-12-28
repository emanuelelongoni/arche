# Notes on "One clap"

Written by Opus 5.6, 28 December 2026. Design: `to-algebra` (on PR 2173).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Balloon pops in Hagia Sophia, 2010, Bissera Pentcheva, more than ten seconds | [Icons of Sound, auralizations](https://ccrma.stanford.edu/groups/iconsofsound/auralizations/) | page. Four recordings, on 5 and 6 May and 9 December 2010 |
| The choir in a concert hall in California | [Cappella Romana](https://en.wikipedia.org/wiki/Cappella_Romana), 2013 in Bing Hall, Stanford; the use of convolution in real time is on the page above | both |
| Huygens 1659 | [Tautochrone curve](https://en.wikipedia.org/wiki/Tautochrone_curve) | page; his book is of 1673 |
| Abel 1823 | the reading `dev.ana.laplace.abel.hill-from-times` | it names the journal |
| Skolem: a method for length 4 at most, announcements of December 2026 | [MathWorld](https://mathworld.wolfram.com/SkolemProblem.html), [2612.20482](https://arxiv.org/abs/2612.20482), [2612.25347](https://arxiv.org/abs/2612.25347) | the first two pages, on 28 December 2026. MathWorld: one announcement (Alpöge, 7 December) with a formal proof that somebody else compared with the statement, others unchecked or conditional. **Read the whole paragraph again before the text goes online** |
| Dokmanić and others 2013, the shape of a room | [Acoustic echoes reveal room shape](https://www.pnas.org/doi/10.1073/pnas.1221464110) | in a search. The sentence on rooms with inner corners says only that we know of no theorem |

The two strange dice are known by the name of George Sicherman; the text names nobody.

## Theorems

The statements of the atoms on PR 2173 (branch `claude/project-thread-ezklrk`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| One click is enough, which rooms can be undone | `ana.laplace.machine` | the same |
| Taking away one echo | `x.ana.laplace.echo` | the text adds the way from the end, the exact price of undoing, and several echoes |
| One tap is enough | `ana.laplace.impulse` (a) | the text proves it for the swing and says that it holds for every such equation |
| $K = 1/P$ | `ana.laplace.impulse` (c) | the same |
| All answers bounded, roots | `ana.laplace.impulse` (d) | the same, with another proof |
| Prices of derivatives and products | `ana.laplace.rules` | the same |
| Prices know the promise | `ana.laplace.unique` | the text has another proof, with a formula for the total, for integrable streams |
| A ripple | `ana.laplace.false-near` | the same idea |
| The hill from the times | `ana.laplace.abel` | the same |
| A third of an integral | `x.ana.laplace.half` | the same |
| Two rooms swallow nothing, a circle | `x.ana.laplace.zero-product` | lists only |

What no atom was found to hold is in `mathematics.yaml`. Nothing is marked *On trust*.

Least worked out: in try roots and try one, that every free motion is a mixture of $t^je^{\lambda t}$ is used as known, and that $k * g$ solves the equation of any order is said to go as for the swing.

## Checked, and not

`check.mjs` tests by numbers: the rooms, undoing from both ends with its bounds, the free motion, the second tap, one tap against a direct solution of the equation, the prices, the tickets and the totals, the size of the factors, the worst push against its bound, the times on three tracks, the cycloid, the circle, the dice, the feedback and the pills.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.

On 28 December 2026 the questions under "Still open" were compared with the results listed in the [catalogue of 764 preprints](https://github.com/openai/math/blob/main/CONTENTS.md). None of them settles one of these questions.
