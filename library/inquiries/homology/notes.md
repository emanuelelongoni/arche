# Notes on "Around nothing"

Written by Opus 5.6, 27 December 2026.

## Sources

Opened on 27 December 2026. Of the two papers only the page with the abstract was read. The articles of the encyclopaedia are not original sources, and the papers of Betti, Poincaré and Vaughan were not opened.

| Sentence | Source |
|---|---|
| Betti 1871, Poincaré 1895 | [Homology (mathematics)](https://en.wikipedia.org/wiki/Homology_(mathematics)) |
| Poincaré named the numbers after Betti | [Betti number](https://en.wikipedia.org/wiki/Betti_number) |
| Sensors that do not know where they are, 2007 | de Silva and Ghrist, [Coverage in sensor networks via persistent homology](https://msp.org/agt/2007/7-1/p16.xhtml), abstract |
| Vaughan about 1977 | [Inscribed square problem](https://en.wikipedia.org/wiki/Inscribed_square_problem) |
| The shape made of numbers | Björner, [A cell complex in number theory](https://arxiv.org/abs/1101.5704), abstract |
| The growth of the sum and the Riemann hypothesis | [Mertens function](https://en.wikipedia.org/wiki/Mertens_function) |
| Two proofs of the Riemann hypothesis announced | [Banks](https://arxiv.org/abs/2612.09198), an account of the proof by Alpöge and Claude; [Hassanat](https://arxiv.org/abs/2612.08225), on the review that has begun; [the second proof](https://github.com/openai/math/blob/main/lean/docs/384.md), scope of the formal version, with a [report on two independent runs](https://onthewire.ai/article/openai-says-it-has-proved-the-extended-riemann-hypothesis-and-two-independent-ru). Abstracts, scope and report read, on 28 December 2026. **This will date** |

The proof about the fence, by the parity of a ray, was worked out for this text. It is not taken from the paper, which uses other conditions.

## On trust

Still without a proof in the text or in the library:

1. Pulling a thread without a break comes down to steps across faces and to taking out pieces that run to and fro.
2. The growth of the sum in "Still open" and the Riemann hypothesis are equivalent. `nt.explicit.riemann-hypothesis` is about another sum, over the prime powers, and does not say this.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `top.singular.simplicial`, `grp.undecidable.novikov-boone`, `top.homotopy.deformation`, `top.singular.homotopy`.

New in the text on 28 December 2026: how every net is cut into a simplicial complex, for `top.singular.simplicial`, and that words in a group are threads in a net with one corner, for `grp.undecidable.novikov-boone`.

## The twisted band over a table

Chapter 6 is the longest proof. "Two names for one place" proves the case of flat triangles and points here for the rest. The steps are: a round that fills outside each of two sets, with a difference that fills outside their common part, fills outside both; an arc leaves no hole outside; outside a closed curve the linking number tells everything; a twisted band gives even numbers, and a thread with the number 2; then fractions show a way that whole numbers forbid. All fillings are made by joining to a tip, which has to avoid finitely many planes and lines. How often a closed skin goes about a point is read off from a ray. The linking number of a wild curve is that of a fine polygon with corners in the order of the curve, and the text proves that all fine polygons give the same number, by cutting a chain into triangles so small that each is avoided by some filling. That a band has fine nets of triangles with the edge and the middle line among their lines is used without a proof.

## Theorems

These atoms say something near to a claim of the text. Titles and statements were read, and not compared word by word. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| A rim is a round | `top.simplicial.boundary` |
| The number $p$ | `top.simplicial.components` |
| The account $V - E + F = p - h + c$ | `top.simplicial.euler` (triangles only, for a field) |
| The torus has 1, 2, 1 | `top.simplicial.torus` (one net) |
| The disc and the band, with whole numbers and with fractions | `top.simplicial.projective-plane` (one net) |
| Two nets on one shape | `top.singular.simplicial` (c), for simplicial complexes; the text first cuts each net into such a complex |
| Results that come from heights | `comb.heights.differences`, `comb.heights.loops` |
| Exchange rates | `x.comb.heights.rates` |
| The linking number | `top.intersections.linking` (smooth curves, by an integral) |
| Two blankets | `top.simplicial.mayer-vietoris` |
| The bars | `ring.quivers.barcode` (b), by adding earlier columns to later ones |

Three differences of convention. The sign of a crossing here is the opposite of the one in `top.intersections.linking` (c): the upper thread to the east and the lower one to the south count $+1$ here. Whether the number is $0$, or even, does not depend on this. A difference of heights is here the beginning less the end, in `comb.heights.differences` the end less the beginning. And `top.simplicial.torus` calculates with one net of seven corners, while `top.singular.simplicial` (c) speaks of nets of triangles, so a glued polygon has to be cut into such a net first. The passage after the task `refine` does this.

No atom was found, by a search through names and words, for these: heights and rounds as the two parts of all results; the watched forest; the task of the two walls for closed sets in space; what an arc or a closed curve leaves outside; no twisted band over a table; the surface of the drilled cube; the shape made of numbers.

## Neighbours

"The price of a turn" and "Two names for one place" count $V - E + F$ on glued polygons. Here the number is taken as known, and the text asks what stands on the other side of the equation. "One is left over" has Sperner's lemma and Brouwer's theorem, so they are not told here. "Rock, paper, scissors" is a problem in "The crossing"; here the game is only named. The readings "Which sign is wrong" and "Around the lamp" are linked in chapter 4.

## Checked, and not

`check.mjs` tests by numbers the counts of the text on nets, the piece-by-piece account, the sensors of the piece, the split of results, the two threads, the shuffles, the bars, the hexagon and the numbers up to 30. A test by numbers proves none of the general statements, and nothing in chapter 6 but the linking number of the picture is tested.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. A script used every piece at 1100 and 390 pixels and measured that its height does not change. Safari, Firefox and a real phone were not tried. Which claims have a certificate, and for what scope, is written in `mathematics.yaml`. The independent review by GPT-6.3 Astra, with its findings and the answers, is in the comments on pull request 2177.
