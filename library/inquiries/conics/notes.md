# Notes on "The curve that comes back"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026. "Search" means that only the summary of a search result was read, not the source itself.

| Sentence | Source |
|---|---|
| The rod with two pins in two grooves | [Trammel of Archimedes](https://en.wikipedia.org/wiki/Trammel_of_Archimedes) |
| The two theorems on conjugate half diameters are ascribed to Apollonius | common knowledge; the page [Conjugate diameters](https://en.wikipedia.org/wiki/Conjugate_diameters) has only the one on areas, as older than Newton |
| Möbius 1843, Hamilton "The Hodograph" 1847 | J. F. Cariñena, M. F. Rañada, M. Santander, [A new look at the Feynman hodograph approach](https://arxiv.org/abs/1605.01204), introduction and references |
| Feynman's lecture of 13 March 1964, the circle of velocities | the same paper; [Feynman's Lost Lecture](https://en.wikipedia.org/wiki/Feynman%27s_Lost_Lecture) for the day. That he turned the circle by a right angle: search |
| Bertrand 1873 | [Bertrand's theorem](https://en.wikipedia.org/wiki/Bertrand%27s_theorem) |
| Newton had several pairs of pulls; Kasner and later Arnold found $(A + 3)(B + 3) = 4$ | [arXiv 2103.04308](https://arxiv.org/abs/2103.04308), the passages on history. That the circle through the centre is one of Newton's examples: common knowledge (Principia, Book I, Proposition 7), not opened |
| Kaloshin and Sorrentino, small changes of an ellipse | [arXiv 1612.09194](https://arxiv.org/abs/1612.09194), December 2016, abstract and Main Theorem with the definition of "rationally integrable" before it (read on 31 December 2026): caustics of rotation number $1/q$ for all $q > 2$ |
| Bialy and Mironov, tables with a centre | [arXiv 2008.03566](https://arxiv.org/abs/2008.03566), abstract: the domain between the edge and the invariant curve of the 4-periodic orbits is foliated by invariant curves |
| Birkhoff's question is open in general | M. Bialy, A. Mironov, [Integrable billiards and related topics](https://arxiv.org/abs/2510.03790), abstract; the question itself: search |
| Finitely many shapes for five bodies, for nearly all masses | T. S. Tomar, [arXiv 2610.13100](https://arxiv.org/abs/2610.13100), abstract, which also claims the rest. The year 2012 and the case of four bodies (Hampton, Moeckel): search |
| A part for six bodies | Z. Chen, Z. Tong, [arXiv 2610.23329](https://arxiv.org/abs/2610.23329), abstract, October 2026 |

**Look again before this goes online:** everything under "Still open".

## On trust

Nothing in the main line. Used with a link to the library: the law of the mirror for the parabola, the product of the distances of the foci from a tangent, the tangents by folding. Told as history, and no argument leans on it: Bertrand's theorem, who found the rule with $(A + 3)(B + 3) = 4$ (the rule itself is calculated in the text), "Still open".

## Theorems

| Claim | Atom |
|---|---|
| Kepler's three laws, for $E < 0$ | `ana.ode.kepler` (another proof) |
| The velocities lie on a circle; the three kinds of orbits | `geo.mechanics.velocity-circle` (its proof is the one of try hodograph and try flatness) |
| Tangents by folding | `geo.table.folds` |
| The product of the two distances | `geo.table.focal-product` |
| The mirror of the parabola | `geo.conics.reflection-parabola` |
| Conics by distances | `geo.conics.focal` |

`mathematics.yaml` has the further claims that seemed to need one, without a certificate. It is a selection: small steps and the answers to examples with numbers are not in it.

## Neighbours

The eight readings of `conics` have the two balls in the cone, folding, the ball on the elliptic table, five points, Pascal and Poncelet. None has the ladder, the two turns, the square, a pull, the fountain, the circle of velocities, or the cone over the plane of the orbits. The treatise `halves` tells the law of areas with jerks; here it is one line. The treatise `horizon` has Pascal's theorem, which is left out here. The inquiry `contraction` solves Kepler's equation for the time, which is left out, too.

## Checked, and not

`check.mjs` tests by numbers: the curves of the dot and of the board, the nails, the conjugate half diameters, the law of the Sun for the square of a pull, a push and nothing, the length and the time of the orbit, the dome and the best aim, the region around the Sun, the folds and the velocities, the three sightings, the ellipse that turns, the edge under the ladder, the foci of the cut, the points in reach at the speed of escape, the pairs of pulls for a few exponents, and that small inputs of the pieces are named rightly. Of the four problems it tests the rolling disc, the shorter half axis of the ellipse around the debris, the numbers of the transfer and the pull with the fifth power. That all pieces of the satellite meet again is not tested, only proved.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece at both widths.
