# Notes on "One for all"

Written by Opus 5.6, 30 December 2026.

## Sources

Opened on 29 December 2026. The works of Kőnig, Berger, Steiner, Perron, Weierstrass, Lebesgue, Moser, Gibbs, Brass and Sharifi, and Panraksa and Wichiramala themselves were not opened.

| Sentence | Source |
|---|---|
| Berger 1990, "seemingly impossible" | Escardó, [Seemingly impossible functional programs](https://math.andrej.com/2007/09/28/seemingly-impossible-functional-programs/), 28 September 2007 |
| Perron's joke | [Perron's paradox](https://susam.net/perrons-paradox.html), as shown by a search |
| Steiner and Dirichlet | a [sheet of the University of Gothenburg](https://www.math.chalmers.se/Math/Grundutb/GU/MMG720/S17/isoperi_en.pdf), opened |
| Weierstrass 1870, with the integral and the end points | [an account of the example](https://diagonalargument.com/2020/04/30/weierstrasss-smackdown-of-dirichlets-principle/) |
| Lebesgue 1914; 0.8441 (Gibbs, preprint of 2018) and 0.832 (Brass and Sharifi, 2005) | [Lebesgue's universal covering problem](https://en.wikipedia.org/wiki/Lebesgue%27s_universal_covering_problem) |
| Moser 1966; the slice of a disc (Panraksa and Wichiramala, 2021) | [Moser's worm problem](https://en.wikipedia.org/wiki/Moser%27s_worm_problem) |

**Look again before this goes online:** the numbers in "Still open". The abstracts of [2608.30538](https://arxiv.org/abs/2608.30538) (31 August 2026) and [2609.21968](https://arxiv.org/abs/2609.21968) (18 September 2026) were opened on 29 December 2026. They are preprints, and their mathematics was not checked.

The game with the box of balls is known from Raymond Smullyan and Martin Gardner. No source for it was opened, so the text names nobody. The rule with $k$ balls in step $k$, with its numbers, was worked out for this text. The statement on coloured numbers is known as Brown's lemma. Nothing here is claimed to be new.

## On trust

In the main line these are given with a short reason only: that a form without dents which lies in another one has no longer border; that the rope around a form is not longer than its fence; and that no procedure decides for two programs whether they agree on all whole numbers. The section "Still open" reports without proof.

## Theorems

These atoms say something near to a claim of the text. Titles and statements were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| The endless branch | `comb.ramsey.konig` |
| Compact, and closed and bounded sets | `top.compact.three-forms`, `top.finite.induction`. Neither states the case of $d$ coordinates, which the text gets by cutting into $2^d$ parts |
| The best one is there | `x.top.finite.best-answer`, part (a) |
| Selection of forms without dents | `geo.convex-bodies.selection` |
| The fence | `ana.fourier.isoperimetric`, `geo.integral.isoperimetric` |
| Candles | `top.compact.dini` |
| One distance for the whole stretch | `top.compact.heine-cantor` |

For the others no atom was found by a search through names and words.

## Neighbours

"The sum of its parts" (`measure`, on two unmerged branches) covers the fractions by intervals of a small total length; a task with awnings was taken out of this text for that reason. "Exactly twice" has one tolerance for all, proved by halving, and here it is proved by umbrellas of half the size. It also has the longest triangle on a billiard table and the curve that fills a square; neither is used. Perron's joke stands also in the reading on the fastest kilometre, which is linked. "No draw" has the endless crowd with colours of pairs and equal steps, "All in one row" the jigsaw on the endless floor, "The left sock" the price of choosing. The readings on compact spaces have margins, products, new points and the colouring of the plane; none of their problems is repeated. The reading on the isoperimetric theorem proves it with waves for smooth fences, and is linked.

## Checked, and not

`check.mjs` tests by numbers: random plays with the balls, the bounds 1, 11 and 111, the plays with 4 and 14 steps and the formulas for the larger ones; that the search gives the true answer for its four questions, by looking for a stream with the answer yes among the $4096$ beginnings of twelve places, until the first one is found or all have been tried; that the cutting of the street stops for the three choices where everybody has an umbrella, and that the keepers cover their pieces; that in the fourth choice the piece at one third is still without a keeper after 14 rounds; the hinge; forms with the same table; the longest waits in the two calm texts up to 20 000 letters; the costs of the roads; the product of ten numbers; that every word of five letters contains $11$, $00$ or $0101$, and that $1010$ contains none of them. None of this proves the general statements.

Every chapter was opened in Chromium at 1280 and 390 pixels with all answers unfolded, and every piece was used. Safari, Firefox and a real phone were not tried. No proof has a certificate.

## Reviewed

An Opus 5.6 subagent that did not write the text read all of it on 29 December 2026 and reported six serious and twenty-one smaller points, then read the corrections and reported four serious and ten smaller ones. All are answered. Its last proposals were put in and read by it once more.
