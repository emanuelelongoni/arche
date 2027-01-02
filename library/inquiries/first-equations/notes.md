# Notes on "Four beetles"

Written by Opus 5.6, 28 December 2026 to 2 January 2027. Design: `first-equations` (on the base branch `claude/inquiry-uniform-fibres`).

## Sources

| Sentence | Source | Read |
|---|---|---|
| D'Ancona's figures of the fish markets, 1914 to 1918, and Volterra | [Lotka–Volterra equations](https://en.wikipedia.org/wiki/Lotka%E2%80%93Volterra_equations), [Umberto D'Ancona](https://en.wikipedia.org/wiki/Umberto_D%27Ancona) | sections on history |
| Liouville 1841 on Riccati's equation: solvable by quadratures for no other exponents than the known ones | [Riccati equation](https://encyclopediaofmath.org/wiki/Riccati_equation) in the Encyclopedia of Mathematics | as a search gave it. Our equation is y' + ay² = bx^α with α = 1, and 4k/(1 − 2k) = 1 has no whole solution k |
| Square wheels in museums | [Square wheel](https://en.wikipedia.org/wiki/Square_wheel) | page |
| Lorenz 1963, Tucker | [Lorenz system](https://en.wikipedia.org/wiki/Lorenz_system) | passage on Tucker, who is dated 2002 there; his announcement is of 1999, hence "around the year 2000" |
| No procedure tells whether a solution lives for ever (Graça, Buescu, Campagnolo) | [Boundedness of the domain of definition is undecidable for polynomial ODEs](https://hdl.handle.net/10400.1/1016) | abstract, as a search gave it |
| Hilbert's sixteenth problem: four rings, thirteen and twenty-five, state of the bound | [Chen, He and Jia, 2612.15971](https://arxiv.org/abs/2612.15971), 10 December 2026 | abstract and introduction. They also report flaws in both proofs, of 1991 and 1992, that one pair of polynomials has finitely many rings, so the text does not claim it |
| A bound for each degree | OpenAI, [CONTENTS.md, entry 143](https://github.com/openai/math/blob/main/CONTENTS.md) | the entry, not the preprint |
| Richardson on the stable shapes, and his conjecture | [Gekhtman, Cyclic Pursuit on Compact Manifolds](https://arxiv.org/abs/1602.03259) | introduction |

The beetles are an old puzzle (Lucas 1877 for three dogs). The duck, the dog and the snowball are old puzzles, too, told here in our own words and numbers.

## Theorems

| In the text | Atom | Comparison |
|---|---|---|
| One future for each beginning | `ana.contract.picard` | linked. Used only where the rule is smooth |
| Continuous dependence on the beginning | `ana.contract.dependence` | linked. In try stays it is used up to a fixed time |
| Closed curves and means of the sharks | `ana.plane-flows.predator` | linked. The text proves both itself |
| All motions end at rest with crowding | `ana.plane-flows.lasalle` | linked, for q > 0 |
| Settling in the plane | `ana.plane-flows.poincare-bendixson` | linked. "near points of rest or round a closed curve" is meant as: the limit set contains a point of rest or is a closed orbit |
| Several solutions through one point | `ana.contract.false-unique` | linked |
| The time is an area, no turning back | `ana.rates.travel-time`, `ana.rates.one-way` | on the base branch only, so not linked. The text proves what it uses |

Everything else is in `mathematics.yaml`. Nothing is marked *On trust*. The slice of rope, the pillar and the outflow of water are laws of physics, and only what follows from the rule is claimed.

Left to others on purpose: the growth that ends on a Friday, the cellar, the swing and the push (readings of this design), the curve of equal times (`to-algebra`).

## Sentences that date

"Still open": both parts. Read entry 143 and its reception again before the text goes online. "We know of no proof."

## Checked, and not

`check.mjs` walks the beetles in small steps and compares them with the formula, tries the rate of the sum for 400 random crowds, integrates the lake, the sharks, the ridge, the epidemic and the dog, rolls wheels with 4, 5, 6 and 9 sides over their roads, and tries all circles of the duck. Nobody but the writer has read the proofs. No claim has a certificate yet.
