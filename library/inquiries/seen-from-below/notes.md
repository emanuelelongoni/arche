# Notes on "Only so much room"

Written by Opus 5.6, 1 January 2027. Design `seen-from-below`. A first draft in the sense of docs/quality: no second session has lifted it yet.

The three readings of this design that exist show the larger field as a space, its elements as linear maps, the minimal polynomial, and that sums of algebraic numbers are algebraic. The text states and proves the count of room once more, in a few lines, because everything rests on it. What it adds is what one can *do* with room: decide equality of sums of roots, bound how near two of them can be, take nested roots apart, recover a number from a mixture, and put marks on a ring.

The sentence for a friend: there is not enough room for anything else.

Turned down as an opening: the school trick for $1/(1+\sqrt2)$ (it opens the reading `room-to-divide`).

## Sources

| Sentence | Source |
|---|---|
| Nobody can prove that a small number of digits is enough | [arXiv 2312.02057](https://arxiv.org/abs/2312.02057) (abstract), [Problem 33](https://topp.openproblem.net/p33), opened |
| Ramanujan's identity; Landau 1989 | [Nested radical](https://en.wikipedia.org/wiki/Nested_radical), opened. Proved in the text |
| Singer 1938 | [Transactions of the AMS 43](https://www.ams.org/tran/1938-043-03/S0002-9947-1938-1501951-4/), record only. Proved in the text |
| Dobble has 55 cards with 8 pictures | [Dobble](https://en.wikipedia.org/wiki/Dobble), opened |
| No other orders up to two thousand million | [arXiv 2003.04929](https://arxiv.org/abs/2003.04929), extract: Baumert and Gordon, cyclic case |
| 1, 2, 4, 8, 13; Hall 1947; Erdős 1976 to 1997 | [PNAS 2025](https://www.pnas.org/doi/10.1073/pnas.2531760123), the authors' copy read (first pages) |

**This will date:** "Still open", and the sentence on Problem 33 in "How close without being equal?". In the list of contents of openai/math of December 2026 nothing was found on either.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Enough room to divide | `fld.extensions.finite-domain`, `fld.extensions.finite` | proved here |
| A map that loses nothing reaches everything | `lin.dimension.injective-iff-surjective` | linked |
| Nothing cancels | `x.fld.galois.square-roots` (primes) | other proof, without Galois theory |
| Sizes multiply | `fld.extensions.product-basis` | proved, linked |
| Every distance once | `comb.designs.difference-sets` (c) | proved here |
| A generator of the numbers other than 0 | `grp.abelian.finite-subgroup-of-field-cyclic` | linked |
| Two planes meet in a line | `lin.dimension.grassmann` | linked |
| Fields with q³ numbers; which lie in which | `fld.finite.inclusion` | linked |
| Taken twice | `fld.extensions.transitive` | proved here |
| Pi is transcendental | `nt.transc.values` | linked |
| A gap; roots under roots; whole ways | none that we found | proved here |

## On trust

Nothing. That a ring with 43 places has no solution was found by trying all possibilities (`check.mjs`). It also follows from `geo.projective.bruck-ryser`.

## Checked, and not

`check.mjs` tests: the digits with 40 places, the products of relatives in exact arithmetic against rounded ones for more than 1,000 choices, the equation of degree 8, the relatives of √1 + … + √n up to n = 13, all rectangles of the piece, all mixtures, marks by search for 7, 13, 21, 31, 43 and 57 places, the 57 cards, the marks with gaps for q = 3, 5, 7, 11. Nobody has reviewed the mathematics independently, and no claim has a certificate. Chromium only.
