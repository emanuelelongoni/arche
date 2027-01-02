# Notes on "Red numbers, blue numbers"

Written by Opus 5.6, 2 January 2027. Design `spectrum`. This is a first draft in the sense of docs/quality: no second session has lifted it yet.

The eight readings of this design tell touching, nilpotents, two pieces, gluing fractions, maps, minimal primes and the surface of Z[X]. The inquiry `ideal-points` tells points as answers, and the map of Z[x]. The text does not repeat them. It asks the opposite question: which shapes are there, and which ring has a given shape?

## Sources

Opened on 2 January 2027.

| Sentence | Source |
|---|---|
| Kaplansky's question; finite shapes of Noetherian rings; height two open; the conjectured conditions of R. and S. Wiegand are not sufficient | [Xin Li, October 2026](https://arxiv.org/abs/2610.33675), abstract and introduction; a preprint |
| Hochster 1969 | [Prime ideal structure in commutative rings](https://doi.org/10.1090/S0002-9947-1969-0251026-X), title and year from Crossref; the statement as in Li's introduction |
| Coquand and Lombardi 2005 | [A short proof for the Krull dimension of a polynomial ring](https://doi.org/10.1080/00029890.2005.11920258), title and year from Crossref; the paper itself was not opened. The law and its proof are written out here |
| The shapes of F_p[x, y], Z[x] and Q[x, y]; Wiegand's conjecture | [arXiv 2102.03492](https://arxiv.org/abs/2102.03492), page 1 |

The sentences on a second curve that meets the first in one point only put condition P5 of that paper into words, for one curve and one point. That it can fail over the fractions comes from points of infinite order on cubic curves. It is told and not proved, and no argument leans on it.

**This will date:** "Still open", and the sentence on the preprint of October 2026 in "Never only a few between".

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| One equation goes down by one floor at most | `ring.dimension.height` (a), r = 1 | linked, used |
| A prime that avoids a set | `ring.spec.separation` | linked, used twice |
| The dimension of polynomial rings | `ring.dimension.polynomials` | there for Noetherian rings with Krull's theorem; here for a field, by counting |
| A ring comes apart | `ring.split.product` | linked |
| Lines and stations | none found | proved here |
| Finite shapes of Noetherian rings | none found | proved here from the two laws before it |

**Links to add** once PR 2176 is merged (its readings are not in this branch): `dev.ring.spec.touching.what-odd-primes-know` after the law "The place at the end", `dev.ring.spec.minimal.two-that-meet` after the roof, `dev.ring.spec.surface.where-curves-meet` in "The same shape".

## On trust

Nothing. Hochster's and Wiegand's theorems are told as history.

## Checked, and not

`check.mjs` tests: which sets of numbers up to 35 the colouring piece accepts; all colourings of the clocks up to 14 hours and of one ring of pairs, by trying all subsets; the elements and the number of parts for all 512 railway maps of the piece; collapse for all pairs up to 80; the number of shapes with two, three and four dots. The pieces were used by a script at 1280 and 390 pixels, brought to their goals and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
