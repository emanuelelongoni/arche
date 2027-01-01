# Notes on "The shrinking island"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source |
|---|---|
| Existence and uniqueness of the motion; area law; two coasts keep their distance; Huisken's quotient never gets worse; the grim reaper and the paperclip as solutions | R. Haslhofer, [Lectures on curve shortening flow](https://arxiv.org/abs/2604.01981) (April 2026), Sections 1, 2, 5 and 6, read there. Section 2: the motion exists and is unique, and at its end the curvature is unbounded. Section 6: the two possible pictures under the magnifying glass |
| Gage and Hamilton 1986, Grayson 1987 | cited in the same lectures and in Qi Sun's paper as the theorem of Gage, Hamilton and Grayson; the years from [Wikipedia](https://en.wikipedia.org/wiki/Curve-shortening_flow) |
| Mullins 1956 with borders of grains; Gage 1983 (the ratio falls) and 1984 (convergence); Huisken 1998 | [Wikipedia](https://en.wikipedia.org/wiki/Curve-shortening_flow), and for Huisken the lectures |
| von Neumann 1952 on foam, Mullins 1956 on grains, the law with $n - 6$; MacPherson and Srolovitz 2007 | the page of [Nature 446, 1053](https://www.nature.com/articles/nature05745), seen in a search only; the page itself could not be opened. The year 1952: search |
| A line on a closed surface shrinks to a point or lives for ever, Grayson 1989 | *Shortening embedded curves*, Ann. of Math. 129, 71–111; not opened. Its theorem with both cases is quoted in this form in [arXiv 2408.11938](https://arxiv.org/abs/2408.11938) (seen in a search) |
| Dumbbells that tear exist, Grayson 1989 | search: several lecture notes |
| On closed surfaces: subsequences come to closed geodesics (Grayson, Gage), the question of uniqueness, and the negative answer | S. Aryan, T.-K. Lee, [arXiv 2608.04855](https://arxiv.org/abs/2608.04855), abstract page, version of 5 August 2026 |
| A loop in space without crossings that shrinks to a point with a singularity of type II; total curvature near $2\pi$; the supposition that this is impossible | Q. Sun, [arXiv 2612.31052](https://arxiv.org/abs/2612.31052), 18 December 2026, abstract and introduction |
| Loops with a convex projection | Q. Sun, [arXiv 2410.08399](https://arxiv.org/abs/2410.08399), abstract, and [arXiv 2510.14863](https://arxiv.org/abs/2510.14863), both after the introduction of the paper before |
| The common mixture of an old net is "commonly conjectured" | J. K. Mason, E. A. Lazar, R. D. MacPherson, D. J. Srolovitz, [arXiv 1507.03379](https://arxiv.org/abs/1507.03379), "has been commonly conjectured" stands in its last section, read there by the reviewer; its beginnings are random nets |

**Look again before this goes online:** the preprints of August and December 2026, and whether somebody has proved anything about old nets.

## On trust

The conclusion of the main line, that every island lives until its area is used up and becomes round, rests on the theorem of Gage, Hamilton and Grayson. The proof that a convex symmetric island never gets less round uses the area formula with multiplicity, for the rings, and that from one coast there is only one way on, for the symmetry. The limit with $\ln2$ uses that limit and integral may be exchanged under a common integrable bound. Told, and named as such: the theorem of Gage, Hamilton and Grayson, Huisken's comparison, Gage's inequality for all convex islands and the limit $4\pi$, the statements on surfaces and in space. The answer to the opening question (both islands vanish at the same moment) uses the first of these, and the text says so.

Used without a proof: the coast stays smooth for some time and there is only one way on (Haslhofer, Section 2).

## Theorems

| Claim | Atom |
|---|---|
| A closed line without crossings makes one full turn | `geo.curves.rotation-index` |
| The isoperimetric inequality | proved here for islands that live to the end; in general `ana.fourier.isoperimetric` |
| The area of the set of points at a distance of at most $r$ from a convex set | `geo.integral.steiner` |
| The sum of the turns on a sphere | `geo.surfaces.gauss-bonnet` |
| A closed way in space turns by at least $2\pi$ | `geo.curves.fenchel` |
| If all angles of a triangle are smaller than $120^\circ$, the point with the smallest sum of distances sees the three sides under equal angles | `geo.plane.fermat` |

What else the text states and proves is in `mathematics.yaml`, without a certificate. Left out are the problems that are only numbers (`past`, `which_tool`).

## Neighbours

The readings of `curves` ask what the bends say about a line that rests: one full turn, lanes, four vertices, constant width, evolutes, knots. Here the line moves. The page `geo.curves.rotation-index` proves Steiner's formula for the strip, which is used here for the rings. The inquiry `triangle` repeats a construction on polygons; it has no speed in it. The inquiry `heat-wave` treats the linear equation of heat.

## Checked, and not

`check.mjs` moves lines by numbers: the loss of area and of $L^2$, the surplus, the roundness of the star at its end, the distance of two coasts, the speed of the reaper, the paperclip and its integral, the exponents of small waves, the mean number of meetings of rings, Bonnesen's and Gage's inequality for three shapes and three ellipses, the angles of the cells, and the loops of lines that cross themselves. Not tested by a computer: the proofs.
