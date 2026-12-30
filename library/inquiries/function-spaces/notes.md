# Notes on "Nearly the same way"

Written by Opus 5.6, 30 December 2026.

## Sources

Opened on 30 December 2026. The works of Fréchet, Alt and Godau, Ascoli, Arzelà, Peano, Tonelli, Bellman, Zalgaller, Besicovitch, Moser, Kolmogorov and Tikhomirov themselves were not opened.

| Sentence | Source |
|---|---|
| The leash and its name | [Fréchet distance](https://en.wikipedia.org/wiki/Fr%C3%A9chet_distance) |
| Signatures; Alt and Godau, a little more than $mn$ steps; no much quicker method under the strong exponential time hypothesis; the title | the introduction of [arXiv 1404.1448](https://arxiv.org/abs/1404.1448) (Bringmann 2014) |
| Kolmogorov and Tikhomirov introduced the $\varepsilon$-entropy of sets of functions | [arXiv 1805.09883](https://arxiv.org/abs/1805.09883), introduction |
| Bellman's question, 1955 | [Bellman's lost-in-a-forest problem](https://en.wikipedia.org/wiki/Bellman%27s_lost-in-a-forest_problem) |
| Zalgaller's length $2.27829\dots$ for the strip, proved; the equilateral triangle solved; the triangle with angles 36, 36, 108 | the abstract and introduction of [arXiv 2607.24483](https://arxiv.org/abs/2607.24483) (Temerev and Doria, a preprint of July 2026) |
| The zigzag of Besicovitch, 1965, and its proof, 2006 | the abstract of [Coulton and Movshovich](https://link.springer.com/doi/10.1007/s10711-006-9107-7); they show that the equilateral triangle with the side $\sqrt{28/27}$ covers every arc of the length $1$ |
| Tonelli sequences | [arXiv 1202.1152](https://arxiv.org/abs/1202.1152), section 2 |
| Moser's question, the bounds $\frac\pi{12}$ and $0.2322$ | [Moser's worm problem](https://en.wikipedia.org/wiki/Moser%27s_worm_problem) |
| The bounds $0.239$ and $0.24633\dots$, a claim | the abstract of [arXiv 2609.21968](https://arxiv.org/abs/2609.21968) (Keller, September 2026) |

**Look again before this goes online:** "Still open", and the preprints of 2026. A series of preprints by Zhipeng Deng (arXiv 2412.10686 and 2606.13987) describes a general method for the forest by finer and finer nets. It is not named in the text, which speaks of a method that gives the exact answer.

The exact number $2^{n-1}$ was worked out for this text without a source at hand. It is surely known. Nothing here is claimed to be new.

## On trust

Reported without proof, and no argument leans on it: the theorem of Bringmann, the best walks for the strip and for the triangle, the law about each bounded time (proved in the library), the space in which nobody can obey (proved in the library), "Still open".

## Theorems

| Claim | Atom |
|---|---|
| Walkers crowd together | `ana.contract.arzela-ascoli`, `top.mapping.ascoli` |
| Somebody can always obey | `ana.contract.peano` (the text needs only laws that do not depend on time, bounded on the whole plane) |
| At most one right meaning | `top.mapping.one-topology` |
| During each bounded time | `top.mapping.wishes`, `top.mapping.uniform-on-compacts` |
| Nobody can obey in a space with infinitely many directions | `top.mapping.false-everywhere` |

For the others no atom was found by a search through names and words.

## Neighbours

The seven readings on spaces of maps ask what a film is, build the topology from wishes, prove Ascoli's theorem twice, and treat attempts by Euler's polygons. None of their examples opens a chapter here. Peano's theorem is proved here by a delay. "Where on the track?" uses the formula for a function that is nowhere steeper than a bound; one problem here uses it again for the best imitation. "Back where it began" and the readings on turns use a dog on a leash for turning numbers, which is another matter.

## Checked, and not

`check.mjs` tests by numbers: the three judges, the leash against all ways, the reports and their number, the fewest turns, the two sides of the triangle, the late skater, the clocks, the hills and hollows, the best imitation. None of this proves the general statements.
