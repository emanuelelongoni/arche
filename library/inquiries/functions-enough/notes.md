# Notes on "Where on the track?"

Written by Opus 5.6, 30 December 2026.

## Sources

Opened on 30 December 2026. The works of Hilbert, Arnold, Kolmogorov, Vitushkin, McShane, Kirszbraun, Takens, Rényi, Heppes, Kelly, Ulam and McKay themselves were not opened.

| Sentence | Source |
|---|---|
| Takens 1981, $2m + 1$ readings for generic pairs of a motion and a reading | the introduction of [arXiv 1710.00128](https://arxiv.org/abs/1710.00128) |
| Hilbert's thirteenth problem, its history, the algebraic question open | [Hilbert's thirteenth problem](https://en.wikipedia.org/wiki/Hilbert%27s_thirteenth_problem) |
| Arnold, nineteen years old, 1957 | [Vladimir Arnold](https://en.wikipedia.org/wiki/Vladimir_Arnold) |
| Kolmogorov 1957, $2n + 1$ sums; Vitushkin 1954 and 1964 | [Composite function](https://encyclopediaofmath.org/wiki/Composite_function), Encyclopedia of Mathematics |
| McShane 1934, Kirszbraun 1934 | [Kirszbraun theorem](https://en.wikipedia.org/wiki/Kirszbraun_theorem) |
| Rényi 1952, Heppes 1956 | [arXiv 1406.0781](https://arxiv.org/abs/1406.0781), Theorem 2.1 |
| Reconstruction conjecture, McKay | [MathWorld](https://mathworld.wolfram.com/GraphReconstructionConjecture.html) and the abstract of [arXiv 2604.16567](https://arxiv.org/abs/2604.16567) |

**Look again before this goes online:** "Still open".

The proof of the theorem on five sums follows a known line: five shifted patterns and a majority of three. The steps with fractions and $\sqrt2$, and all numbers, were worked out for this text without a source at hand. The clock with equal hands, the kite with its partner, the shadows and the table of sums are known puzzles. Nothing here is claimed to be new.

## On trust

That the network of five towns and that of three houses and three wells cannot be drawn without crossings, the theorem of Menger and Nöbeling, that the surface of a ball needs three numbers (proved in the reading that is linked), that $n$ numbers between $0$ and $1$ cannot be told by fewer than $n$, the theorem of Kirszbraun, the theorem of Takens, the theorem on $n$ numbers with $2n + 1$ sums, the results of Vitushkin, and that every continuous real function on a closed subset of a normal space can be continued to the whole space (proved in the reading that is linked). "Still open" reports without proof.

## Theorems

These atoms say something near to a claim of the text. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| Networks that cannot be drawn | `comb.graphs.k5` for the count, `comb.minors.planar`, Remarks, for the step from a drawing to the count (quoted there, not proved) |
| $2m + 1$ numbers | `top.dimension.embedding` |
| Enough is enough for everything | `top.functions.compact-coordinates` |
| Every continuous real function on a closed subset of a normal space extends to the space | `top.compact.tietze` |

For the others no atom was found by a search through names and words.

## Neighbours

"A map from a table" asks which tables are distances and how many places know a new one; here the kite uses a bag of distances without names, and the stations use distances to bound the possible readings. Besides these there are the distance along the surface of a ball, the distance of two bags, and a distance made from a list of readings. "No draw" has five points and convex quadrilaterals; the photograph of the five towns does not use them. "Corners, walls and water" uses the curve $(t, t^2, t^3)$ for polytopes, here it joins the towns of a network. The six readings on functions build them from open sets, from weights and by correction; they are linked, and none of their problems is repeated, except that the comparison of opposite places on a circle returns in one task about a field.

## Checked, and not

`check.mjs` tests by numbers: at least two places for sampled readings strictly between the extremes, two constant stretches, the second reading, the photographs from a grid of directions, slightly offset, the two shapes, the stations, three of five sheets, two refinements in the manner of the five functions with one vote for the function $xy$ (at sampled points, and without keeping to the reserve that the proof prescribes), the table of sums, the hexagon, the clock. None of this proves the general statements.

Every chapter was opened in Chromium at 1280 and 390 pixels with all answers unfolded, and every piece was used. Safari, Firefox and a real phone were not tried. No proof has a certificate.

## Reviewed

A session of Opus 5.6 that had not written the text read it on 30 December 2026, with its own programs, all pieces and all sources. It found eleven serious faults, among them the points at the ends of the stretch that belong to no street, and a false reason in the construction of the five functions. All were corrected, and the reason why five sheets are needed was added on its advice. It then read the corrected passages once more. It is the same model as the writer, so this does not replace a review by another one.
