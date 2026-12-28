# Notes on "Two tracks in the snow"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026, or found by a search of that day where the table says so.

| Sentence | Source |
|---|---|
| A bicycle can leave one track that is not straight, from a piece that is flat at both ends | [Finn 2002, page of the MAA](https://maa.org/programs/maa-awards/writing-awards/can-a-bicycle-create-a-unicycle-track), found by a search. The article was not opened |
| Siegel on three primes, Alaoglu and Erdős 1944, two primes | [Four exponentials conjecture](https://en.wikipedia.org/wiki/Four_exponentials_conjecture) |
| The preprint of December 2026 on Schanuel's conjecture | number 382 of the [catalogue of OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md), read there and not in the paper |
| Landau's bounds, Kolmogorov, no formula with a beginning | [Landau–Kolmogorov inequality](https://en.wikipedia.org/wiki/Landau%E2%80%93Kolmogorov_inequality) |
| The ellipse in the triangle, Siebeck 1864 | [Marden's theorem](https://en.wikipedia.org/wiki/Marden%27s_theorem) |
| Sendov 1959, Tao 2020, the proof of August 2026 | [Sendov's conjecture](https://en.wikipedia.org/wiki/Sendov%27s_conjecture), [Tao, 12 August 2026](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/), found by a search |
| Casas-Alvero: known degrees, the conditional proof | [arXiv 2501.09272](https://arxiv.org/abs/2501.09272), [arXiv 1707.04754](https://arxiv.org/abs/1707.04754), found by a search. The year 2001 has no source opened |
| fg + 1 | [arXiv 1205.1015](https://arxiv.org/abs/1205.1015), found by a search, which also gave an article of 2026 that says that it is not understood |

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| Somewhere the slope is the average | `ana.deriv.mean-value`, `ana.deriv.rolle` | Proved again, in a few lines |
| The signs of a sum of powers | `ring.roots.descartes` | Linked. The bound by the number of terms, for any exponents, is proved here |
| A convex function lies above its tangents | `ana.deriv.convex` | Used |
| The list of tangents | `prob.deviations.legendre` | Proved here for functions with a slope everywhere |
| The devil's staircase | `ana.lebesgue.false-staircase` | Built here in words, its continuity is told and not proved in the text |
| All slopes at one place | `ana.deriv.false-taylor` | The flat function is treated again |

What no atom was found to hold is in `mathematics.yaml`. The older short page asks for slopes without limits, for a description of all slopes, and for glue. Nothing of this is answered here. In particular the text does not build a function that is flat at both ends of a piece.

## On trust

Nothing. The ellipse in the triangle, the proof of Sendov's conjecture, the theorem on three primes and the single track are told as history with a source, and no argument uses them.

## Sentences that date

"Still open", the end of "Whole for every whole number" (one preprint of December 2026), and the sentence on rides with a beginning.

## Checked, and not

`check.mjs` recalculates the numbers of the pieces: the constant length, the number of zeros by Sturm's theorem, the differences, the curves from lines, the ladder, the staircase, all patterns of the ride with eight pieces of time against the two bounds, and the zeros of the slope. The proofs were read again by their writer. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently.
