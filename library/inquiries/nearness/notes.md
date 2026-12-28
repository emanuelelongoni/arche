# Notes on "A map from a table"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026. Of the originals only the preprints were opened, as abstracts.

| Sentence | Source |
|---|---|
| Fréchet 1910, Kuratowski | [Kuratowski embedding](https://en.wikipedia.org/wiki/Kuratowski_embedding) |
| Buneman 1971, the volume on archaeology and history | [Tree metric](https://mathworld.wolfram.com/TreeMetric.html), [four-point condition](https://mathworld.wolfram.com/Four-PointCondition.html). Older sources may exist: we do not say that he was the first |
| Enflo 1969, the cube | [Per Enflo](https://en.wikipedia.org/wiki/Per_Enflo). His paper could not be opened. The proof here is the usual one by induction |
| Urysohn's space and his death | [Urysohn universal space](https://en.wikipedia.org/wiki/Urysohn_universal_space), [Pavel Urysohn](https://en.wikipedia.org/wiki/Pavel_Urysohn). Newcomers are known as Katětov functions |
| Petty's conjecture, up to dimension five | [arXiv 2610.39967](https://arxiv.org/abs/2610.39967), abstract, and [MathWorld](https://mathworld.wolfram.com/PettyEquilateral-SetConjecture.html), which says that the proof needs an independent assessment |
| Distinct distances | [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s_distinct_distances_problem) and [a post of November 2026](https://functor.network/user/3333/entry/2106), which calls the plane the remaining case. The answer in higher dimensions is number 166 of the catalogue of OpenAI |

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| A distance | `top.base.metric` | The same rules |
| Cut off at 1, the same limits | `ana.near.same-limits` | Only linked |
| Figures with the same distances | `geo.motions.congruence` | Only linked |
| Positive forms are inner products | `lin.spectral.positive` | Used for the law on flat tables |
| Chebyshev, Hoeffding | `prob.finite.markov-chebyshev`, `prob.finite.hoeffding` | Used |
| Few dimensions are enough | `prob.concentration.johnson-lindenstrauss` | Told in words |
| The completion is unique | `ana.near.completion-arrows` | Only linked. The construction with newcomers is proved here |
| A random table of 1 and 2 | `logic.models.random-graph` | The distance 1 is an edge |
| No list of the real numbers | `top.trace.interval-uncountable` | Used |
| The determinant of dependent vectors | `lin.svd.gram` | Used in the last problem |

What no atom was found to hold is in `mathematics.yaml`.

## On trust

Nothing. That the completed house contains every separable space is told as history, with a source, and no argument leans on it.

## Sentences that date

Both parts of "Still open".

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. The pieces were used by a script and looked at in Chromium at 1280 and 390 pixels. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently. Safari, Firefox and a real phone were not tried.
