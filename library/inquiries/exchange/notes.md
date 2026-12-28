# Notes on "Which one first?"

Design `exchange` (#b01242), lane `analysis`. Written by Opus 5.6, 27 December 2026. 8 chapters, 39 tasks, 8 pieces, 4 statements on trust.

## The line of the text

An urn that gains nine balls at each step and is empty at noon, and a game that is fair every evening but wins for certain in the limit. From them the general form: two limits, one behind the other, are two walks to the corner of a table. The law of the corner is proved first, and the later chapters use it: caps and the lighthouses (π²/6), sums without debts (a stick with the pieces 1/m^k), slices, slopes of slopes, slopes of limits. The seventh chapter turns the question round: a magnet is two limits that disagree.

## Theorems and the nearest atoms

Titles and statements were compared, no certificates.

| Here | Atom | Difference |
|---|---|---|
| The corner | `ana.exchange.limits` | The atom has one direction, in a complete space. Here it is an equivalence of three statements, for tables of numbers. The equivalence has no atom. |
| With caps | `ana.exchange.termwise-limit` | The atom is for Banach spaces. |
| Without debts, With debts | `ana.exchange.double-sum` | The atom assumes bounded finite sums. Here the infinite case is included for entries that are at least 0. |
| π²/6 | `ana.series.basel` | The same proof, there in trigonometry, here with the lake. |
| Slices | none found | Proved here for continuous functions, by quartering the rectangle. |
| The slopes of the slopes | `ana.linearise.symmetric` | Another hypothesis: there Df is differentiable at the point, here both mixed slopes are continuous near it. |
| xy(x² − y²)/(x² + y²) | `ana.linearise.false-mixed` | The atom's false claim. |
| The slope of a limit | `ana.exchange.derivative` | The same, for real functions. |
| Always downwards | `top.compact.dini` | Here on an interval, with the limit 0. |
| A magnet | `prob.ising.curie-weiss` | The atom's limits for the spins are for h = 0. The statement here, with h > 0 first, has no atom. |
| Nothing in common | `x.prob.independence.coprime` | Another way to draw the numbers. The limit for numbers up to N has no atom. |
| Perfect powers, the area of sin x / x, x^(−x), the roofs without a slope | none found | Proved here. |

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `prob.ising.curie-weiss`.

Told as news or knowledge from outside, without the mark: The function $F(L,T)$ of the rubber band is physics, and the text says so.

The text no longer says that the magnetisation settles for each $h>0$, nor that both orders agree up to $J=1$. It says what `prob.ising.curie-weiss` proves.

## Sources, opened on 27 December 2026

| Sentence | Source |
|---|---|
| The urn, Littlewood 1953 | [Ross–Littlewood paradox](https://en.wikipedia.org/wiki/Ross%E2%80%93Littlewood_paradox) |
| Cauchy 1821, Abel 1826, Weierstrass, Seidel, Stokes | [Uniform convergence](https://en.wikipedia.org/wiki/Uniform_convergence) |
| Tannery | [Tannery's theorem](https://en.wikipedia.org/wiki/Tannery%27s_theorem) |
| Mengoli 1650, Euler 1734 | [Basel problem](https://en.wikipedia.org/wiki/Basel_problem) |
| The lake | [Wästlund 2010](https://www.math.chalmers.se/~wastlund/Cosmic.pdf), first page read |
| Euler 1737, after a letter from Goldbach | [Goldbach–Euler theorem](https://en.wikipedia.org/wiki/Goldbach%E2%80%93Euler_theorem) |
| Euler and Clairaut 1740, Lindelöf 1867, Schwarz six years later | [Symmetry of second derivatives](https://en.wikipedia.org/wiki/Symmetry_of_second_derivatives) |
| Gough 1805, and the warm rubber band | [Rubber elasticity](https://en.wikipedia.org/wiki/Rubber_elasticity) |
| 770 degrees for iron | [Curie temperature](https://en.wikipedia.org/wiki/Curie_temperature) |
| Johann Bernoulli 1697 | [Sophomore's dream](https://en.wikipedia.org/wiki/Sophomore%27s_dream) |
| The quantum Heisenberg ferromagnet, open in 2012 | [Correggi and Giuliani 2012](https://arxiv.org/abs/1207.4050), introduction read |
| The proof announced in September 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026/paper.pdf) (abstract, introduction, Theorem 1.1), [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/271.md), its statement, and [an independent run](https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/Heisenberg.log), read on 28 December 2026. **This will date** |
| The loss without friction: no proof | [Survey on dyadic models](https://arxiv.org/abs/2209.10203) |
| The calculation of 2025 | [Iyer, Drivas, Eyink, Sreenivasan](https://arxiv.org/abs/2504.13298), abstract read |

A comment on the pull request pointed out the preprint of September 2026, which the first search had missed. A search summary spoke of a proof announced in 1976; that announcement was wrong, and the text does not mention it. The sentence on experiments with turbulence follows the abstract of the paper of 2025.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and all pieces were used by a script at both widths. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
