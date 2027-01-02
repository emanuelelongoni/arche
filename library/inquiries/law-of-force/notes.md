# Notes on "A handful of sparks"

Written by Opus 5.6, 2 January 2027. Design: `law-of-force` (on the base branch `claude/inquiry-uniform-fibres`).

## Sources

Opened on 1 and 2 January 2027.

| Sentence | Source | Read |
|---|---|---|
| Bertrand 1873: only two pulls close all bounded orbits | [Bertrand's theorem](https://en.wikipedia.org/wiki/Bertrand%27s_theorem) | page |
| A ball that sets off without a cause | [Norton's dome](https://en.wikipedia.org/wiki/Norton%27s_dome) | page. The force on the line in the text is the one-dimensional form of it |
| Earnshaw, around 1840 | [Earnshaw's theorem](https://en.wikipedia.org/wiki/Earnshaw%27s_theorem) | page. It gives 1842 for the publication, other places 1839, so the text says "around 1840" |
| Xia 1992, five bodies; Saari on four bodies | [Painlevé conjecture](https://en.wikipedia.org/wiki/Painlev%C3%A9_conjecture), [arXiv 1307.2645](https://arxiv.org/abs/1307.2645) | page; introduction as a search gave it. There the zero volume for more than four bodies is stated as a conjecture |
| Xue, four bodies | [arXiv 1409.0048](https://arxiv.org/abs/1409.0048), Acta Mathematica 224 (2020) | abstract |
| Smale's sixth problem | [Smale's problems](https://en.wikipedia.org/wiki/Smale%27s_problems) | page |
| Five and six bodies, October 2026 | [arXiv 2610.16107](https://arxiv.org/abs/2610.16107), [arXiv 2610.23329](https://arxiv.org/abs/2610.23329) | abstracts. Preprints. [2610.13100](https://arxiv.org/abs/2610.13100) claims the same for five |
| Galileo on the chords of a circle | common knowledge (Two New Sciences), not opened | |
| Lagrange's triangle, the Trojans of Jupiter | common knowledge, not opened | |

## Theorems

| In the text | Atom | Comparison |
|---|---|---|
| The velocities under gravity run on a circle; ellipse for negative energy | `geo.mechanics.velocity-circle` | linked. The circle is also proved in the text |
| Long axis and period from the energy | `ana.ode.kepler` | linked |
| A steady force keeps the area | `geo.mechanics.flow` | linked; the text proves it for kicks |
| One beginning, one motion | `ana.contract.picard` | linked |
| Mean over a sphere | `ana.pde.mean-value` | linked |

Everything else that no atom was found to hold is in `mathematics.yaml`.

Nothing is marked *On trust*. Bertrand, Xia, Xue, Saari and "Still open" are history with sources; no argument uses them.

Left to others on purpose: the hill of the energy and its summit, falling in air, two pictures of a motion (readings of this design); falling times of any chute (`to-algebra`); equal areas by jerks (`riemann-integral`, `derivative-first`).

## Sentences that date

"Still open": central configurations of five and six bodies, and the volume of the escapes.

## Checked, and not

`check.mjs` compares each formula for a motion with a numerical solution of its law (sparks, threads, gravity, tilted valley, magnetic field), tests the ellipse of safety with random points, the formula for the time of a swing and its reversal with an unsymmetrical valley, the area of the patch under five laws, Lagrange's triangle with random masses, and the quickest chute by trying angles. No one but the writer has read the proofs, and no claim has a certificate yet.
