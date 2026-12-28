# Patterns on a ball, and what a triangle cannot miss

December 2026. The inquiry "All places alike" (`fourier-series`) took on trust that the pure patterns on a ball come in families of 1, 3, 5, 7, … members, that a rule which treats all places and directions alike has one factor for each family, and that the turns mix each family completely. It also told of Pompeiu's question about figures on a carpet. This note says what was missing and how it is proved now. Written by Opus 5.6. The entries are drafts, without a Lean certificate and without an independent review.

## Found

- Nothing on spherical harmonics or on Pompeiu's question was in the library, and no open pull request had it. The nearest entries are `top.haar.su-two` (the same phenomenon for polynomials in two complex variables), `ana.approx.legendre` and `ana.waves.shift`.
- TauCeti, at the commit that `lean/` pins, has the algebra of harmonic polynomials: the dimension of each family (`MvPolynomial.finrank_range_harmonicSphereRestriction_eq_choose_sub`), the density of their sums (`MvPolynomial.topologicalClosure_iSup_range_harmonicSphereRestriction`), the action of the orthogonal group, and the orthogonality of different degrees (`TauCeti.integral_harmonicSphereRestriction_mul_eq_zero`). No statement was found there that a family is irreducible, nor the formula of Funk and Hecke, nor Pompeiu's question. These declarations were read, not compiled.

## Written

| Fact | Entry |
|---|---|
| The families have 1, 3, 5, 7, … members, and nothing hides from all of them | `ana.sphere.families` |
| No part of a family is closed under turns; a map that respects turns is a number on each family | `ana.sphere.irreducible` |
| A rule that adds and treats all places and directions alike has one factor for each family | `ana.sphere.one-factor` |
| Exactly one pattern of each family is round about a given axis | `ana.sphere.axis` |
| Slices of equal height have equal area | `ana.sphere.slices` |
| Averages over great circles see the even part and nothing else | `ana.sphere.great-circles` |
| Caps of 63.4 degrees miss a pattern | `ana.sphere.false-caps` |
| Every triangle and every parallelogram, so also the square, misses nothing | `ana.figures.triangle` |
| The equation for the four corners has only polynomials as solutions | `ana.figures.corners`, `x.ana.figures.corners` |
| A disc misses a wave; a square that is not turned misses one | `ana.figures.false-disc`, `ana.figures.false-shifts` |

The reading `dev.ana.sphere.one-factor.half-a-globe` tells the part on the ball.

## Where the arguments come from

- The patterns on the ball: standard ideas, written out here. That a family has no smaller part is proved by averaging around an axis; that different families are perpendicular follows from it, because their dimensions differ. No theorem on divergence is used.
- Triangles and parallelograms: worked out here. The average over a parallelogram gives an equation for its four corners. It holds for every angle, so it may be differentiated in the angle, and two derivatives separate the two sides. What remains says that all fourth differences with steps of one length are zero, so the function is a polynomial. We do not know whether this argument is in print.
- History: L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*, Annales de l'Institut Fourier 23 (1973), 125-154, [introduction](https://aif.centre-mersenne.org/item/10.5802/aif.474.pdf). It says that Pompeiu proved the case of a square for functions with a limit at infinity, that C. Christov removed this condition and treated triangles and parallelograms, and that every polygon misses nothing.

## Not proved

Which figures miss nothing, in general. The theorem of 1973 on all polygons is mentioned as history, and no argument leans on it.
