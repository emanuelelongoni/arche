# Notes on "Held at both ends"

Written by Opus 5.6, 28 December 2026. Design: `two-ends` (on PR 2173).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Green, a miller near Nottingham, largely self-taught, essay of 1828 on electricity | [George Green](https://en.wikipedia.org/wiki/George_Green_(mathematician)) | page |
| Sturm and Liouville | [Sturm–Liouville theory](https://en.wikipedia.org/wiki/Sturm%E2%80%93Liouville_theory) | page, which has the names and no years of the papers. The 1830s are common knowledge and were not checked against a source |
| Bernoulli's series for the hanging chain, 1730s | the reading `dev.ana.ends.singular.hanging-chain` | it names the volume for 1732 and 1733, printed in 1738 |
| Kac 1966; Gordon, Webb and Wolpert 1992, concave polygons | [Hearing the shape of a drum](https://en.wikipedia.org/wiki/Hearing_the_shape_of_a_drum) | page |
| Convex drums, smooth drums: open | a search of 28 December 2026 (several sources say so) | search only. Look again before the text goes online |
| Pólya's conjecture: tiles, balls | [Filonov, Levitin, Polterovich, Sher, 2203.07696](https://arxiv.org/abs/2203.07696) | abstract, in a search |
| Pólya's conjecture for all planar drums without holes | [Tang and Wang, 2610.13139](https://arxiv.org/abs/2610.13139) | abstract. A preprint of October 2026. Look again before the text goes online |
| Pólya's conjecture in all sufficiently high dimensions | [He, Tang and Wang, 2612.09612](https://hexagonmath.org/2612.09612v1) | abstract and comments, 27 December 2026, through an extract of the page. A preliminary draft; the authors report a formal version in Lean, not replayed here. Look again before the text goes online |

## Theorems

The statements of the atoms on PR 2173 (branch `claude/project-thread-ezklrk`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| Glue, the exchange of the places | `ana.ends.green` | springs $q \ge 0$ and two held ends in the text |
| Two shapes exchange a constant | `ana.ends.identity` | the homogeneous case |
| Against the push | `x.ana.ends.against-the-push` | the same numbers |
| When the rhythm is a tone | `ana.ends.alternative` | the text includes a push at one place |
| One tone for each number of bellies | `ana.ends.tones` | two held ends, $q = 0$ |
| The time of a wave | `ana.ends.far-tones` | the text has a bound for each $n$, the atom only the limit, with weaker conditions |
| Every shape is a mixture | `ana.ends.basis` | other proof, by the zeros and Jacobi's square, with a bound; shapes with finitely many smooth pieces only |
| A push contains all tones | `ana.ends.trace` | the text has the places $x = s$, uniformly, with an elementary proof |
| Bounds for the first tone | `x.ana.ends.squeeze` | the upper bound is the same |
| The hanging chain, all threads | `ana.ends.chain` | the same. The text says in a few sentences what has to be changed in the proof for ropes that are pulled everywhere; this is the least worked out step |
| The factorial series | `ana.ends.false-formal` | the atom's example may be another one |

What no atom was found to hold is in `mathematics.yaml`.

In try border the text gives the mean of $G(s,s)$ only. That the tones have the same sum for $1 \le a < 2$ is not claimed on the page and stands in `mathematics.yaml` as `gentle-ends`, because it would complete the picture (it was checked with the zeros of Bessel functions on paper).

Nothing is marked *On trust*. Quoted without proof is only the history and what stands under "Still open". For the hanging chain the text says in a few sentences what has to be changed in the proof for ropes that are pulled everywhere; these changes are the least worked out step.

Left to others on purpose: masses on springs and finite interlacing (`spectral`), plucked strings in time and heat (`heat-wave`), best approximation (`nearest`), pure sine series (`fourier-series`).

## Checked, and not

`check.mjs` tests by numbers, for three ropes: the exchange, the hidden pull, the tones and their zeros, that shapes are perpendicular, the growth of the last angle, the bound with the time of a wave for twelve tones, the remainder of a mixture, the sum of the reciprocals, the bounds for the first tone, the rope that calculates; for the chain its tones and threads; the rope without tones; the thicker rope; and the factorial series.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.

On 28 December 2026 the questions under "Still open" were compared with the results listed in the [catalogue of 764 preprints](https://github.com/openai/math/blob/main/CONTENTS.md). None of them settles one of these questions.
