# Notes on "One for all"

Written by Opus 5.6, 30 December 2026.

## Sources

Opened on 29 December 2026. The works of Kőnig, Berger, Steiner, Perron, Weierstrass, Lebesgue, Moser, Gibbs, Brass and Sharifi, and Panraksa and Wichiramala themselves were not opened.

| Sentence | Source |
|---|---|
| Berger 1990, "seemingly impossible" | Escardó, [Seemingly impossible functional programs](https://math.andrej.com/2007/09/28/seemingly-impossible-functional-programs/), 28 September 2007 |
| Perron's joke | [Perron's paradox](https://susam.net/perrons-paradox.html), as shown by a search |
| Steiner, and the answer to Dirichlet | an [essay on the history of the isoperimetric problem](https://etd.auburn.edu/handle/10415/8207), as shown by a search. The text says "is said to" |
| Weierstrass 1870, with the integral and the end points | [an account of the example](https://diagonalargument.com/2020/04/30/weierstrasss-smackdown-of-dirichlets-principle/) |
| Lebesgue 1914; 0.8441 (Gibbs, preprint of 2018) and 0.832 (Brass and Sharifi, 2005) | [Lebesgue's universal covering problem](https://en.wikipedia.org/wiki/Lebesgue%27s_universal_covering_problem) |
| Moser 1966; the slice of a disc (Panraksa and Wichiramala, 2021); 0.2322 | [Moser's worm problem](https://en.wikipedia.org/wiki/Moser%27s_worm_problem) |

**Look again before this goes online:** the numbers in "Still open". A preprint of 2026 (arXiv 2606.04458) claims the better lower bound 0.833 for the smallest cover. It was not checked and is not mentioned.

The game with the box of balls is known from Raymond Smullyan and Martin Gardner. No source for it was opened, so the text names nobody. The rule with $k$ balls in step $k$, with its numbers, was worked out for this text. The statement on coloured numbers is known as Brown's lemma. Nothing here is claimed to be new.

## On trust

In the main line: that a form without dents which lies in another one has no longer border is given with a short reason only; that a point outside a closed form without dents can be separated from it by a line is used without proof; and that no procedure decides for two programs whether they agree on all whole numbers is only mentioned. The section "Still open" reports without proof.

## Theorems

These atoms say something near to a claim of the text. Titles and statements were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| The endless branch | `comb.ramsey.konig` |
| Compact, and closed and bounded sets | `top.compact.three-forms`, `top.finite.induction` |
| The best one is there | `x.top.finite.best-answer`, part (a) |
| Selection of forms without dents | `geo.convex-bodies.selection` |
| The fence | `ana.fourier.isoperimetric`, `geo.integral.isoperimetric` |
| Candles | `top.compact.dini` |

For the others no atom was found by a search through names and words.

## Neighbours

"Exactly twice" has one tolerance for all, the best triangle on a billiard table and the curve that fills a square; none of them is used. "No draw" has the endless crowd with colours of pairs and equal steps, "All in one row" the jigsaw on the endless floor, "The left sock" the price of choosing. The readings on compact spaces have margins, products, new points and the colouring of the plane; none of their problems is repeated. The reading on the isoperimetric theorem proves it with waves, and is linked.

## Checked, and not

`check.mjs` tests by numbers: random plays with the balls, the bounds 1, 11 and 111, the plays with 4 and 14 steps and the formulas for the larger ones; that the search gives the true answer for its four questions, against all beginnings of twelve places; that the cutting of the street stops and the keepers cover their pieces; the hinge; forms with the same table; the longest waits in the two calm texts up to 20 000 letters; the costs of the roads; the product of ten numbers; the five letters without a forbidden word. None of this proves the general statements.

Every chapter was opened in Chromium at 1280 and 390 pixels with all answers unfolded, and every piece was used. Safari, Firefox and a real phone were not tried. No proof has a certificate.
