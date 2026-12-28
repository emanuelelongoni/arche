# Notes on "Heat and waves"

Written by Opus 5.6, 28 December 2026. Design: `heat-wave` (on PR 2173).

## Sources

Looked up on 28 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Iron: 0.23 square centimetres per second | [Thermal diffusivity](https://en.wikipedia.org/wiki/Thermal_diffusivity) | page, 23 mm²/s |
| Thomson: one degree Fahrenheit for 50 feet, 7000 degrees, 98 million years, between 20 and 400 million | [On the Secular Cooling of the Earth](https://zapatopi.net/kelvin/papers/on_the_secular_cooling_of_the_earth.html) | paragraphs 6, 10, 11. The part with the formulas is not on that page. The 400 square feet in a year are a number of our task, which fits his result; the text does not say that it is his |
| Thomson's date, Perry 1895, former assistant, heat of radioactivity 1903 | [Kelvin](https://en.wikipedia.org/wiki/William_Thomson,_1st_Baron_Kelvin), [John Perry](https://en.wikipedia.org/wiki/John_Perry_(engineer)) | pages |
| Hopf 1950, Cole 1951 | [Burgers' equation](https://en.wikipedia.org/wiki/Burgers%27_equation) | page |
| The shadow of the arc | known, going back to Schwarz; see [2101.07941](https://arxiv.org/pdf/2101.07941) | in a search. The text names nobody |
| The last trace: plates with holes, plates without holes | [MathWorld](https://mathworld.wolfram.com/HotSpotsConjecture.html); the proof of September 2026 for smooth rims: [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/369.md) with its [statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/HotSpots.lean) and [an independent run](https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/HotSpots.log); rims with corners: [Bañuelos, 2611.41035](https://arxiv.org/abs/2611.41035), abstract | read on 28 December 2026. The written proofs are preprints. Look again before the text goes online |
| Convex bodies in many dimensions | [de Dios Pont, 2412.06344](https://arxiv.org/abs/2412.06344) | abstract. For three dimensions a search found neither a proof nor a counterexample among convex bodies; a star-shaped one was announced in October 2026 ([2610.19908](https://arxiv.org/pdf/2610.19908)). Look again before the text goes online |
| Rauch, 1974 | common knowledge | not checked at a source |
| Hadamard's question on claps | several papers in a search, among them [McLenaghan 1982](https://www.numdam.org/article/AIHPA_1982__37_3_211_0.pdf) | search only |

The value for the ground in the problem with the cellar (0.5 square millimetres per second) is an assumption of the task.

## Theorems

The statements of the atoms on PR 2173 (branch `claude/project-thread-ezklrk`) were read for this comparison. No certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| Two running shapes, a push on a line | `ana.pde.wave` | the same; the text also uses the formula for shapes with corners, and says so |
| A string between two walls | `ana.spread.string`, `x.ana.spread.pluck` | the same |
| A clap ends | `ana.spread.space` | the same |
| The bell, every start is a sum of bells | `ana.pde.heat-kernel` | the text says it in a sentence |
| What a warm spot forgets | `ana.spread.forget` | the text compares with the bell at the centre and gets a sharper bound, for starts that are not negative |
| Two hot spots | `x.ana.spread.two-lumps` | the same |
| Nothing is lost | `ana.spread.recover`, `x.ana.pde.heat-unique` | the text has a rod with ends on ice and a bound, by convexity of the logarithm |
| 25 degrees, averages, the maximum | `x.ana.pde.square`, `ana.pde.mean-value`, `ana.pde.maximum` | the same |
| The round plate | `ana.pde.poisson-ball` | the text has the geometric form for the plane, with its own proof |
| The start loses its power | `ana.spread.settle` | the same |
| Breaking, jumps, two films, lost energy, Cole and Hopf | `ana.pde.burgers`, `ana.conservation.jump`, `ana.spread.two-starts`, `x.ana.spread.lost-energy`, `ana.spread.cole-hopf` | the same |

What no atom was found to hold is in `mathematics.yaml`. Nothing is marked *On trust*.

Least worked out: in try still the convex logarithm on an endless rod (the boundary terms are said to vanish), and that the finger takes away all that moves under it, which is a model and is called a supposition in the text.

## Checked, and not

`check.mjs` tests by numbers: the plucked string, the finger, the blind spots, the three claps, total and spread of a warm spot, the bound on what is forgotten, the convexity, the shadow against Poisson's integral and the mean over circles, the films with little friction, the twelfth, and that only the total is left for five falling ramps.

What was looked at in a browser stands in the pull request. The claims in `mathematics.yaml` have certificates by GPT-6.3 Astra, and Opus 5.6 compared each with its claim. Nobody has reviewed the text as a whole independently.
