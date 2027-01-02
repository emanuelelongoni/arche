# Notes on "All places alike"

Design `fourier-series` (#006b57), lane `analysis`. Written by Opus 5.6, 27 December 2026. 8 chapters, 33 tasks, 8 pieces, 3 statements on trust.

## The line of the text

Five points in a ring, replaced by the midpoints of the sides again and again, end as a pentagon seen from the side. The reason is a list of five pure figures, which every rule that treats all places alike only multiplies. With a factor 0 a figure is removed: Napoleon's theorem, and the theorem of Petr, Douglas and Neumann. On a ring without corners the rule is a camera out of focus, the pure patterns are the waves, and one has to prove that nothing hides from all of them. Then a walk with an irrational turn (first digits of the powers of 2), and results that must be flat (rhythmic canons, drummers at different paces). The last chapter has the limits: small factors, rules that do not add, the ball.

## Theorems and the nearest atoms

Titles and statements were compared, no certificates. The atoms are those of `claude/inquiry-uniform-fibres`.

| Here | Atom | Difference |
|---|---|---|
| The factors of a rule on n places | `ana.finfourier.circulant` | The same for a matrix. The sign in the exponent is the other one. |
| Five figures are enough | `ana.finfourier.transform`, `ana.finfourier.characters-basis` | The atoms are for all finite abelian groups. |
| From five points to an oval | none found | Proved here. |
| Finding a ring from its midpoints | `x.ana.finfourier.midpoints` | The same question. |
| Napoleon's theorem | `geo.plane.napoleon` | The same. The areas have no atom. |
| Everything but one | `geo.shapes.polygons` | The atom leaves out any m; here m = 1. |
| The list of factors | none found | Proved here from the law of the figures. |
| The pure patterns | `ana.waves.shift` | The atom is an equivalence, here one direction is stated. |
| A function that hides from all powers | `ana.waves.false-moments` | The atom's false claim. Its witness was not compared. |
| Nothing hides, first sentence | `ana.fourier.unique` | The same. |
| Nothing hides, the approach by finite sums | `ana.fourier.fejer` | Another weight: here powers of the cosine, with binomial numbers as factors. |
| If the sizes of the shares have a finite sum | `ana.fourier-pointwise.absolutely` | The atom gives a condition on f for this. The sentence itself has no atom of its own that was found. |
| For some patterns the sum does not tend to f | `ana.fourier.divergence` | Only mentioned here. |
| The camera: found again exactly if the length is irrational | none found | Proved here. |
| Every arc gets its due | `ana.fourier.weyl` | The atom is the criterion, for any sequence. |
| First digits of the powers of 2 | `ana.orbit-means.eg-leading-digits`, `x.ana.fourier.first-digit` | The same shares. |
| One of the two is silent | `ana.finfourier.convolution` | The atom has the product of the shares. The statement on canons has no atom. |
| Three strokes; from an endless canon to a ring; the largest gap occurs twice | none found | Proved here. |
| Two dice | none found | Proved here. |
| One whole side | `comb.games.integer-side` | The same. |
| Without slow waves | `ana.waves.sign-changes` | The same. |
| The best ring | `x.ana.waves.polygon` | The same as (a). |

## On trust

Still without a proof in the text or in the library:

1. The families of 1, 3, 5, 7, … pure patterns on the ball.

Told as news or knowledge from outside, without the mark: The powers of 3/2, and the question of Pompeiu.

## Sources, opened on 27 December 2026

| Sentence | Source |
|---|---|
| Varignon's parallelogram | [Varignon's theorem and midpoint polygons](https://en.wikipedia.org/wiki/Midpoint_polygon) |
| Darboux 1878 | Listed there as a reference. The paper itself was not opened. |
| Dublin 1820, the almanac for 1825, Napoleon not mentioned | [Napoleon's theorem](https://en.wikipedia.org/wiki/Napoleon%27s_theorem) |
| Petr 1905, Douglas and Neumann around 1940 | [Petr–Douglas–Neumann theorem](https://en.wikipedia.org/wiki/Petr%E2%80%93Douglas%E2%80%93Neumann_theorem) |
| Weyl, Sierpiński, Bohl, 1909 and 1910 | [Equidistribution theorem](https://en.wikipedia.org/wiki/Equidistribution_theorem) |
| Newcomb 1881 | [Benford's law](https://en.wikipedia.org/wiki/Benford%27s_law) |
| Rhythmic canon | [Canon](https://en.wikipedia.org/wiki/Canon_(music)) |
| Erdős 1950, Mirsky and Newman, Davenport and Rado | [Covering system](https://en.wikipedia.org/wiki/Covering_system) |
| The powers of 3/2: a hundred million calculated, not even known to be dense | [Neeley, Taylor-Rodriguez, Veerman, Roth 2018](https://arxiv.org/abs/1806.03559) |
| Pompeiu 1929, the figure with ten bulges, figures with a corner | [Colbrook, Stepaniants 2026](https://arxiv.org/abs/2608.01579) |
| Infinitely many other figures | [Cao-Labora, de Dios Pont 2026](https://arxiv.org/abs/2608.05114) |

The two papers of 2026 are preprints. "Nobody has a list" is our own conclusion from them. For the powers of 3/2 a search in December 2026 found nothing later. The corner stands for the condition in the paper: a counterexample whose boundary is connected and Lipschitz has an analytic boundary.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and all pieces were used by a script at both widths. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
