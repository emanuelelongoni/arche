# Notes on "A small step"

Design `best-linear` (#2b5797), lane 17. Written by Opus 5.6, 29 December 2026. Nothing on trust.

## The line of the text

A glass over a bent sheet shows one linear map. Then steps of other kinds: a distance (the rest is never negative, which gives the least sum of distances with a converse), a crossing point (Snellius), a turn that differs along a string (Clairaut, an integral as a derivative), the pushes of the sides of a polygon (the edge as the slope of the area, and the isoperimetric inequality as the derivative of the inequality of Brunn and Minkowski), zeros and coefficients (the way back), a derivative known everywhere (rigidity, and folding), and the places without a derivative (the heap of sand). The readings hold the square of a matrix, partial derivatives, the symmetric second derivative, the constant of integration and the determinant: they are linked and not told again.

## Theorems and the nearest atoms

Titles and statements were compared, no certificates.

| Here | Atom | Difference |
|---|---|---|
| The derivative | `ana.linearise.derivative` | the same, in words |
| Only one | `ana.linearise.first-properties` | the same |
| A map after a map | `ana.linearise.chain` | linked |
| Same derivative, a shift | `ana.linearise.antiderivatives` | linked |
| Second derivatives | `ana.linearise.symmetric` | linked, with a weaker hypothesis there |
| Way back | `ana.contract.inverse-function` | linked |
| Roots of areas | `ana.lebesgue.brunn-minkowski` | linked; here the proof for bricks, in the plane |
| Fence | `ana.lebesgue.isoperimetric` | there with the lower limit of the peel, here with the sides of a polygon |

All others: `mathematics.yaml`.

## Sources, opened on 28 December 2026

| Sentence | Source |
|---|---|
| Wilkinson 1963, the change by 2^-23, the zeros after it, "most traumatic experience" (1984) | [Wilkinson's polynomial](https://en.wikipedia.org/wiki/Wilkinson%27s_polynomial) |
| Snellius | [Snell's law](https://en.wikipedia.org/wiki/Snell%27s_law) |
| Noether 1918 | [Noether's theorem](https://en.wikipedia.org/wiki/Noether%27s_theorem) |
| Kelvin 1887, Weaire and Phelan 1993, nobody has proved it | [Weaire–Phelan structure](https://en.wikipedia.org/wiki/Weaire%E2%80%93Phelan_structure). **This will date** |
| Roads: proofs of December 2026, checked by computer | The records of Ji Zeng (the inequality) and Adam Henriksson (the sharp value) in the Palomar registry, 18 December 2026, opened on 2 January 2027, and the statement that the second one proves, read at commit f177a941 of its repository. We have not built the proofs again. The manuscripts are [2612.20640](https://arxiv.org/abs/2612.20640) and [2612.29841](https://arxiv.org/abs/2612.29841). **This will date** |
| A gap in the proof of 1990 | search result only (survey 2511.18217 and Wikipedia), not opened |
| Roads in space: open, and not the simplex | [arXiv 1101.2117](https://arxiv.org/abs/1101.2117) (2011), read in a search result, and a list of open problems. **This will date** |
| Clairaut; Rademacher; Hales, paper of 2001 | the pages on Clairaut's relation, Rademacher's theorem and the honeycomb theorem |

## Checked, and not

`check.mjs` tests the pieces and the numbers. No claim has a certificate, and nobody has reviewed the mathematics independently.
