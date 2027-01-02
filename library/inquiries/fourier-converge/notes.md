# Notes on "Never below zero"

Design `fourier-converge` (#9a3412), lane 17. Written by Opus 5.6, 2 January 2027. Nothing on trust.

## The line of the text

A sum of falling sines stays positive between 0 and pi: its waves never agree. So the question becomes what keeps waves from agreeing. Three ways to come back: the sizes have a finite sum (an ellipse measured with a few points), shares like one over n (late averages, finitely many hills), a good approximation (the sum up to N loses only a logarithm). Between them two warnings: strong waves can be calm (signs), and the same waves explode if the loudest come first. Then series that come from no function, and the cosines, where a weight that is never below zero decides once more.

The readings hold the convergence at a point with a slope, the excess at a jump, the bad function, and large gaps; they are linked and not told again. The reading on the bad function also names Riemann's idea of integrating twice; here the last two steps of Cantor's proof are done as tasks.

## Theorems and the nearest atoms

| Here | Atom | Difference |
|---|---|---|
| Never below zero | none found | `mathematics.yaml` |
| Finite sum of sizes | `ana.fourier.smooth` (a) | linked |
| What the points see | `ana.wavelets.aliasing` | the atom is about the line; here the circle |
| Shares like one over n | none found | `mathematics.yaml` |
| Finitely many hills | `ana.fourier-pointwise.jordan` | the atom gives convergence at a point; here uniform |
| Signs | none found | `mathematics.yaml` |
| Calm, with the power one half | `ana.fourier-pointwise.absolutely`, `ana.fourier-pointwise.false-half` | linked; the second atom has a counterexample of its own |
| The loudest first | none found | `mathematics.yaml` |
| Never much worse than the best, A small demand | `ana.fourier-pointwise.dini` | the atom is about a point |
| What sines must obey, Falling and hollow | none found | `mathematics.yaml` |
| Cantor | `ana.fourier-pointwise.uniqueness`, `.second-differences` | linked |
| Carleson | `ana.fourier-mean.carleson` | reported only, no step rests on it. The atom on this branch quotes the theorem; the proof is in PR 2988 |

## Sources, opened or searched on 2 January 2027

| Sentence | Source |
|---|---|
| Fejér 1910, Jackson 1911, Gronwall 1912; Landau's proof | search results from several papers on the inequality, among them [arXiv 1504.06705](https://arxiv.org/abs/1504.06705); the originals were not opened |
| Golay, Shapiro, Rudin | [Shapiro polynomials](https://en.wikipedia.org/wiki/Shapiro_polynomials) and a search for Golay's spectrometry |
| Flat signs 2026 | OpenAI's catalogue, family 076. **This will date** |
| Hardy 1910 | title and year from the publisher's page in a search; the statement of the theorem there was not read |
| Dirichlet 1829, Jordan 1881 | [Dirichlet and Jordan test](https://en.wikipedia.org/wiki/Dirichlet%E2%80%93Jordan_test), from a search |
| Körner 1999 | search result with the abstract, [the article](https://link.springer.com/article/10.1007/BF01274186) |
| Ulyanov's question, answer no | [arXiv 2612.36759](https://arxiv.org/abs/2612.36759), abstract and introduction. **This will date**: first version, 22 December 2026, proof not checked |
| Round sums in the plane | [arXiv 1901.03028](https://arxiv.org/abs/1901.03028), introduction; a search on 2 January 2027 found no answer. **This will date** |

## Checked, and not

`check.mjs` tests the pieces and the numbers: the sines up to 60 waves, the ellipse, the signs up to 256 waves, the order of 64 waves, the weight up to a million, the twins. No claim has a certificate, and nobody has reviewed the mathematics independently.
