# Notes on "Only so much room"

Written by Opus 5.6, 1 January 2027. Design `seen-from-below`. A first draft in the sense of docs/quality: no second session has lifted it yet.

The three readings of this design that exist show the larger field as a space, its elements as linear maps, the minimal polynomial, and that sums of algebraic numbers are algebraic. The text states and proves the count of room once more, in a few lines, because everything rests on it. What it adds is what one can *do* with room: decide equality of sums of roots, bound how near two of them can be, take nested roots apart, recover a number from a mixture, and read a bag of coins from one total. (A first version had marks on a ring, after Singer. This now stands in `finite-fields`.)

The sentence for a friend: there is not enough room for anything else.

Turned down as an opening: the school trick for $1/(1+\sqrt2)$ (it opens the reading `room-to-divide`).

## Sources

| Sentence | Source |
|---|---|
| Nobody can prove that a small number of digits is enough | [arXiv 2312.02057](https://arxiv.org/abs/2312.02057) (abstract), [Problem 33](https://topp.openproblem.net/p33), opened |
| Ramanujan's identity; Landau 1989 | [Nested radical](https://en.wikipedia.org/wiki/Nested_radical), opened. Proved in the text |
| Bose and Chowla 1962 | [O'Bryant's survey](https://arxiv.org/abs/math/0407117), section on sets with h > 2 and its list of references, opened. Proved in the text |
| Chor and Rivest 1984, Vaudenay 2001 | [record with abstract](https://people.csail.mit.edu/rivest/pubs/CR84.bib.txt), [EPFL](https://infoscience.epfl.ch/entities/publication/21409feb-d421-4d89-a375-b986c710e695/articledetails), both opened |
| Two coins: the best bound, the question of Erdős; three coins: the factor is not known | [arXiv 2612.41028](https://arxiv.org/abs/2612.41028) of 24 December 2026 and [arXiv 2105.03706](https://arxiv.org/abs/2105.03706), first pages read |

**This will date:** "Still open", and the sentence on Problem 33 in "How close without being equal?". In the list of contents of openai/math of December 2026 nothing was found on either.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Enough room to divide | `fld.extensions.finite-domain`, `fld.extensions.finite` | proved here |
| A map that loses nothing reaches everything | `lin.dimension.injective-iff-surjective` | linked |
| Nothing cancels | `x.fld.galois.square-roots` (primes) | other proof, without Galois theory |
| Sizes multiply | `fld.extensions.product-basis` | proved, linked |
| A generator of the numbers other than 0 | `grp.abelian.finite-subgroup-of-field-cyclic` | linked |
| Fields with q³ numbers; which lie in which | `fld.finite.inclusion` | linked |
| One total tells all | none that we found (`comb.designs.difference-sets` is near) | proved here |
| Taken twice | `fld.extensions.transitive` | proved here |
| Pi is transcendental | `nt.transc.values` | linked |
| A gap; roots under roots; whole ways | none that we found | proved here |

## On trust

Nothing. That 5, 12 and 24 grams are the least possible was found by trying all choices (`check.mjs`).

## Checked, and not

`check.mjs` tests: the digits with 40 places, the products of relatives in exact arithmetic against rounded ones for more than 1,000 choices, the equation of degree 8, the relatives of √1 + … + √n up to n = 13, all rectangles of the piece, all mixtures, the weights from fields for q = 3, 5, 7 and up to four coins, also with an unknown number of coins. Nobody has reviewed the mathematics independently, and no claim has a certificate. Chromium only.
