# Notes on "A pushed pile"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026, or found by a search of that day where the table says so.

| Sentence | Source |
|---|---|
| Kepler, the wedding of 1613, the merchant's stick, the book | [MacTutor, Kepler](https://mathshistory.st-andrews.ac.uk/Biographies/Kepler/) |
| Saint-Vincent, Sarasa 1649 | [History of logarithms](https://en.wikipedia.org/wiki/History_of_logarithms) |
| Mamikon, 1959 | [Visual calculus](https://en.wikipedia.org/wiki/Visual_calculus). The dog is not treated there |
| Barbier 1860, the noodle | [Barbier's theorem](https://en.wikipedia.org/wiki/Barbier%27s_theorem), [Buffon's noodle](https://en.wikipedia.org/wiki/Buffon%27s_noodle) |
| Schwarz's lantern and the textbook (Serret, 1868) | [Schwarz lantern](https://en.wikipedia.org/wiki/Schwarz_lantern) |
| Equal integrals, Kontsevich and Zagier | [Ayoub, notes](https://user.math.uzh.ch/ayoub/PDF-Files/periods-GKZ.pdf), found by a search, which showed no proof up to December 2026 |
| The smallest cover, 0.832 and 0.8441 | [arXiv 2512.04023](https://arxiv.org/abs/2512.04023), [arXiv 2606.04458](https://arxiv.org/abs/2606.04458), found by a search |
| Cavalieri in the seventeenth century, Buffon in the eighteenth | common knowledge, no source opened |

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| Adding up in layers | `ana.integral.fubini` | Used for the principle of Cavalieri |
| A continuous function has an integral | `ana.integral.continuous` | Linked. That two demands leave one number is proved here |
| The area grows with the slope f(x) | `ana.integral.fundamental-one`, `ana.integral.fundamental-two` | Proved again from the two demands |
| The noodle | `geo.integral.buffon`, `geo.integral.crofton` | Linked. Proved here for wires of straight pieces and for the circle, not for all curves |
| The mean shadow of a convex body | `geo.integral.cauchy-surface`, `geo.integral.cauchy-bodies` | Linked. Proved here for the cube only |
| Perimeters of convex figures | `geo.integral.perimeter` | Used for constant width and for the line that crosses |
| Better places for the cuts | `ana.approx.gauss-quadrature` | Linked |

What no atom was found to hold is in `mathematics.yaml`. The older short page asks for an integral that multiplies, for good places to look at a function, and for the distance of functions. Nothing of this is answered here.

## On trust

Nothing. The two open problems and the history have a source, and no argument uses them.

## Sentences that date

"Still open", with its two numbers and with December 2026.

## Checked, and not

`check.mjs` recalculates the numbers of the pieces and of the text: the steps, the bodies with three cuts, the ring and the pipes, the tangents and the areas that they sweep, the mean crossings of the four wires over a fine grid of positions, the shadow of the cube, the lantern triangle by triangle, the pizza, the plough and the integral with a tangent. The proofs were read again by their writer. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently.
