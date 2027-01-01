# Notes on "Which root is meant?"

Written by Opus 5.6, 29 December 2026. Design `places-for-a-field`.

The readings of this design show what an embedding is, when an extension is normal, how many embeddings there are, and when roots coincide. The text recalls only the theorem on one root and the count. It asks what the *other* embeddings are good for: they forbid figures (a square cut into rectangles of one shape), they decide what is a sum of squares, and they arrange a pattern without a period.

## Sources

| Sentence | Source |
|---|---|
| Freiling and Rinne 1994, Laczkovich and Szekeres 1995; the criterion | [Dividing a square into similar rectangles](https://en.wikipedia.org/wiki/Dividing_a_square_into_similar_rectangles) (opened; gives one half), [arXiv 1604.00316](https://arxiv.org/abs/1604.00316) (extracts; gives both). The papers themselves were not opened. Both halves are proved in the text |
| Hilbert 1902, Siegel 1921, four squares | [arXiv 2005.06566](https://arxiv.org/abs/2005.06566), seen through a search |
| Brooks, Smith, Stone and Tutte 1940, squares and circuits | see the notes of `walks` |
| Shechtman 1982, aluminium and manganese, order ten | [Quasicrystal](https://en.wikipedia.org/wiki/Quasicrystal), opened |
| e and pi satisfy no equation together: announced December 2026 as a consequence of Schanuel's conjecture | [MathWorld](https://mathworld.wolfram.com/SchanuelsConjecture.html), [checks of the formal version](https://math.mit.edu/~drew/schanuel/), extracts; the same words as in `irrational` |

**This will date:** "Still open".

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Where one root may go | `fld.embeddings.one-root` | the entry also lets the small field move; proved here |
| Numbers of K(a) are polynomials in a | `fld.extensions.one-element` | linked |
| Different embeddings do not cancel | `fld.galois.independence` | the entry is more general; proved here |
| At most the degree; exactly the degree over the fractions | `fld.embeddings.count` | the first part is proved here, the second linked |
| All roots in the same place | `fld.embeddings.normal` | linked |
| Many embeddings of the complex numbers | `fld.transcendental.complex-automorphisms` | linked |
| Dehn on squares | `comb.tilings.squares` | linked, used in one closing problem |
| Four squares | `nt.squares.four-squares` | linked |
| How often a turning walk visits an arc | `nt.approx.equidistribution` | linked; used for a half-open arc |
| Pi and e are transcendental | `nt.transc.values` | linked |
| Squares made of one shape; sums of squares from both places; the fence | none that we found | proved here |

## On trust

Nothing.

## Checked, and not

`check.mjs` tests: the three dictionaries and that no other image of x works, all 1554 lists of the piece with strips (areas, shapes, roots to the right of the axis), the formula with positive fractions for 200 random polynomials in exact arithmetic, the shapes of the second piece, the choice of t for sums of squares, 50 posts against a search through the grid, 80 posts of the wider window, the share of long gaps among 20,000, the three angles. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
