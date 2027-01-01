# Notes on "How bad can it get?"

Design `operators` (#7a0f4f), lane 17. Written by Opus 5.6, 29 December 2026. Nothing on trust.

## The line of the text

The norm as the worst case (forecasts), the distance of two rules, products. Light between walls: the geometric series, the ball round an invertible map and that its radius is sharp. Powers: running totals, the rate per step, two stable maps that are unstable in turn. $PQ - QP = 1$. Averaging rules (Toeplitz) and the gliding hump. Extension by one dimension, Banach limits, Lorentz. Von Neumann's inequality through a larger space in which nothing is lost, and three commuting maps for which it fails. The readings hold continuity, the dual norm, the exponential and quotients: they are linked and not told again.

## Theorems and the nearest atoms

| Here | Atom | Difference |
|---|---|---|
| Norm, its rules | `ana.operators.bounded`, `ana.operators.space` | the same; the second is linked |
| Ball round an invertible map | `ana.contract.perturbation` | linked; the sharp radius is new here |
| The echo | none found with the series | `mathematics.yaml` |
| The long rate | `ana.banach-algebras.spectrum` | there with eigenvalues, linked; here the limit alone |
| Rules that keep limits | `ana.tauberian.toeplitz` | there for all rows, here for finite rows, with a proof |
| One for all | `ana.fourier.uniform-boundedness` | linked |
| One more direction | `ana.duality.extension` | linked; here one step |
| Banach limits | `ana.duality.banach-limit` | linked |
| Von Neumann's inequality | `ana.hilbert.von-neumann` | linked; here a proof for finite dimension |
| Uncertainty | `ana.hilbert.uncertainty` | linked; here the inequality for one vector |

## Sources, opened on 28 and 29 December 2026

| Sentence | Source |
|---|---|
| Boundedness of all products is undecidable, Blondel and Tsitsiklis 2000 | [Joint spectral radius](https://en.wikipedia.org/wiki/Joint_spectral_radius) |
| Nobody knows whether "all products tend to 0" can be decided | Cicone, [arXiv 1502.01506](https://arxiv.org/abs/1502.01506), section on computation (2015). A search in December 2026 found nothing newer. **This will date** |
| Lorentz 1948, both directions | [Almost convergent sequence](https://en.wikipedia.org/wiki/Almost_convergent_sequence) |
| Wielandt 1949, any normed algebra; Wintner 1947 | records of the two papers; the proof is the known one |
| Von Neumann 1951, Andô 1963, Varopoulos 1974 | [MathWorld](https://mathworld.wolfram.com/vonNeumannsInequality.html). The example with five coordinates is the known one of Kaijser and Varopoulos; it is proved in the text |
| No constant for three maps: a manuscript of 20 December 2026 | abstract of [arXiv 2612.33651](https://arxiv.org/abs/2612.33651). MathWorld names two others of the same month. **This will date** |

## Checked, and not

`check.mjs` tests the pieces and the numbers. No claim has a certificate, and nobody has reviewed the mathematics independently.
