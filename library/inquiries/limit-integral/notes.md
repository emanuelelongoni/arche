# Notes on "One child each"

Design `limit-integral` (#00574b), lane 17. Written by Opus 5.6, 1 and 2 January 2027. Nothing on trust.

## The line of the text

A family tree with one child each on average: the mean stays 1, each name dies out. One flat roof, proved by sorting the points by how long one must wait; the theorem on dominated convergence is the same theorem with other sizes; exactly when (little above the roof). The account: Fatou with $f$ itself as the roof, Scheffé, Brezis and Lieb, and why two parts are worth less than one. The right scale: birthdays, the bell, Stirling. Limits without limits at the points: black dots that look grey, and waves that become quiet. Borwein's integrals as a walk. Where it ends: nets of finite sets, and Sierpiński's order. The three moving blocks, the umbrellas and the block that runs over the interval stand in the readings and are only linked. The inquiry `exchange` has the same questions for sums; $\int_0^\infty\frac{\sin x}x\,dx$ stands there with a proof by an exchange, here with another one.

## Theorems and the nearest atoms

| Here | Atom | Difference |
|---|---|---|
| Growing functions | `ana.measure.monotone` | the same, linked |
| Under one roof | `ana.measure.dominated` | special case, proved here directly |
| Any roof of finite area | `ana.measure.dominated` | linked; the proof by another measure is here |
| Little above the roof | `ana.integrate.exactly-when` | only on the working branch, there for convergence in measure; not linked |
| Mass is only lost | `ana.measure.fatou` | linked; here a short proof if $f$ is integrable |
| No loss, the account, half a winner | none found | `mathematics.yaml` |
| The bell, Stirling | `ana.asymptotics.laplace`, `ana.series.stirling` | linked; the roof $(1+t)e^{-t}$ is here |
| Fast waves | `ana.fourier.riemann-lebesgue` | there for continuous functions; the step to a set of positive length is told in the text |
| Two orders | `ana.measure.fubini` | linked |
| Differences of a set | `ana.measure.steinhaus` | linked |

## Sources, opened on 1 and 2 January 2027

| Sentence | Source |
|---|---|
| Galton 1873, Watson, Bienaymé 1845 | [Galton–Watson process](https://en.wikipedia.org/wiki/Galton%E2%80%93Watson_process) |
| Scheffé 1947, Riesz 1928 | [Scheffé's lemma](https://en.wikipedia.org/wiki/Scheff%C3%A9%27s_lemma) |
| Brezis and Lieb 1983 | [Brezis–Lieb lemma](https://en.wikipedia.org/wiki/Brezis%E2%80%93Lieb_lemma) |
| Cantor 1870, smaller and smaller intervals | [arXiv 1503.06845](https://arxiv.org/abs/1503.06845), section 2. Lebesgue for positive length: search only; it is the usual name of the theorem |
| Borwein and Borwein 2001; until 1/111 with the factor 2cos x | [Borwein integral](https://en.wikipedia.org/wiki/Borwein_integral). The walk is known from Majumdar and Trizac 2019 |
| Sierpiński's example, its equivalence with the continuum hypothesis, Gödel and Cohen | [Freiling's axiom of symmetry](https://en.wikipedia.org/wiki/Freiling%27s_axiom_of_symmetry) |
| Products $f(T^nx)g(T^{2n}x)h(T^{3n}x)$ | Mean: Host and Kra 2005, in the papers found by search. Points, two factors: Bourgain 1990, and [arXiv 2610.26388](https://arxiv.org/abs/2610.26388) of October 2026 for two commuting motions. Mixing motions: number 154 in the catalogue github.com/openai/math, October 2026. For three factors in general no proof was found on 1 January 2027. **This will date** |

## Checked, and not

`check.mjs` tests the pieces and the numbers, the value $0.9999999999852\dots$ against the exact fraction. No claim has a certificate, and nobody has reviewed the mathematics independently.
