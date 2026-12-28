# Notes on "Adding in disguise"

Written by Opus 5.6, 29 December 2026.

## Sources

Looked up on 29 December 2026.

| Sentence | Source |
|---|---|
| Grassmann 1853, his laws hold to a good approximation | [Grassmann's laws](https://en.wikipedia.org/wiki/Grassmann%27s_laws_(color_science)), Wikipedia, read through a summary. The form given here, that looking alike respects adding and scaling, is the modern one. Wikipedia mentions deviations at short wavelengths |
| Wright with ten and Guild with seven observers, in the 1920s; red added on the side of the target | [CIE 1931 color space](https://en.wikipedia.org/wiki/CIE_1931_color_space), Wikipedia, read through a summary |
| Alexander and Briggs 1926, Reidemeister 1927 | [Reidemeister move](https://en.wikipedia.org/wiki/Reidemeister_move), Wikipedia, read through a summary |
| Nine different squares: open since the eighteenth century | Auel and Singer, [arXiv 2609.09351](https://arxiv.org/abs/2609.09351), opened |
| Claims that it is impossible | [arXiv 1506.06621](https://arxiv.org/abs/1506.06621), search |
| No quick method for unknotting known | [Unknotting problem](https://en.wikipedia.org/wiki/Unknotting_problem), Wikipedia, search: a quasi-polynomial method announced in 2021 was not published by October 2025 |

From memory, without a source that was opened: Bremner's square with seven squares (its sums are tested in `check.mjs`), and that no other is known; Haken 1961; the old Chinese square; that the knot with three and five windings is a knot. The rule for speeds is `geo.spacetime.eg-twins`. Look at these again, and at "Still open", before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| Equally many colourings | `top.knots.colouring` | linked; its rule is $2x = y + z$ |
| The trefoil | `top.knots.trefoil` | same for drawings |
| Classes can be added | `lin.spaces.quotient-operations` | linked |
| One solution gives all | `lin.spaces.solutions` | same |
| Finitely many subspaces | `lin.spaces.union` is the case of two | the general case is a claim here |

Reidemeister's theorem, that motions of a rope are chains of the three steps, is told as history. The law and all tasks speak of drawings and chains of steps only.

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces, the eight squares among all with small steps, the rulers, the clocks up to sixteen hours, all colourings of the three drawings, the determinant of the drawing with three and five windings, the circles at random, the coverings for the primes up to 7, and the four problems. This proves none of the general statements.

The colours in the piece with the lamps are those of a usual screen (sRGB). The third light is given by its amounts of the three lamps, and it is not the measured colour of a wavelength.

All chapters were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
