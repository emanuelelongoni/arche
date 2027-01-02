# Notes on "Nobody's zero"

Written by Opus 5.6, 2 January 2027. Design: `affine`.

## Sources

Opened on 29 December 2026 or 2 January 2027, unless marked "search" (then only the extract of a search was seen).

| Sentence | Source |
|---|---|
| The jugs 8, 5, 3: Bachet, "mediaeval times"; drawn in barycentric coordinates | [Wikipedia, Water pouring puzzle](https://en.wikipedia.org/wiki/Water_pouring_puzzle), which names Cowley 1926 and Tweedie 1939 |
| Pohlke 1853, Schwarz 1864 | [Wikipedia, Pohlke's theorem](https://en.wikipedia.org/wiki/Pohlke%27s_theorem) |
| The rule of Gauss, Werke II, p. 309, without a proof | [Eastwood and Penrose, arXiv math/0001097](https://arxiv.org/abs/math/0001097), search |
| The order of four weighings | [NIST, SOP 4](https://www.nist.gov/document/sop-4-double-substitution-20190506pdf), section 2.5.1.6, sequences SXXS and XSSX |
| Heilbronn, bound from above | [arXiv 2305.18253](https://arxiv.org/abs/2305.18253), abstract |
| Heilbronn, bound from below, September 2026 | [OpenAI's list, 191](https://github.com/openai/math/blob/main/CONTENTS.md). Not peer reviewed as far as we know |
| Smaller copies: three dimensions | [arXiv 2611.32334](https://arxiv.org/abs/2611.32334), abstract and versions |
| Smaller copies: plane, parallelogram, $2^n$ | [MathWorld](https://mathworld.wolfram.com/HadwigerCoveringConjecture.html), search |

**Look again before this goes online:** "Still open", both paragraphs.

## Theorems

| Here | Atom | |
|---|---|---|
| What a sum of places means | `geo.affine.combination` | same statement |
| Fair maps are linear and a shift | `geo.affine.map-averages` | same |
| One map for two triangles | `geo.affine.determined`, `geo.affine.coordinates` | dimension two |
| Finite sets of turns and mirrors | `geo.plane.finite-group` | linked for the list |
| Figures from their middles | `x.geo.affine.midpoints` (a problem) | the general case, over any field without $2 = 0$ |
| The rest | no atom found | `mathematics.yaml` |

Told as history or news, and no argument leans on it: all of "Still open", and the sentence that the heights of every triangle meet in one point (provable, `geo.plane.euler-line`).

## Checked, and not

`check.mjs` tests by numbers: the frog, the pentagon from its middles, the weights, the triangles round a circle, the ellipse of the piece with its contact and its area, both ways with the jugs and that seven pourings are the least, all amounts for jugs up to 12, the cube with its light and its edge (by a search for the plane), the rule of Gauss, the orders of weighing, the binomial weights, the five corners with their ratios, and all 432 ordered triangles of the plane with nine points.

No certificate, no independent review. Chromium only.
