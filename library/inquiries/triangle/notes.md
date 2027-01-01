# Notes on "Once more"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026. "Search" means that only the summary of a search result was read, not the source itself.

| Sentence | Source |
|---|---|
| Kingston and Synge 1988 studied the sequence and corrected older formulas for the angles; Lax proved the ergodicity in 1990; Ungar made a shift of it in the same year; Alexander wrote words with four letters; Vályi counted $2^n(2^n - 1)$ triangles in 1903 | T. J. Smith, [Primitive Two-Dimensional Words and Iterated Pedal Triangles via Symbolic Coding](https://arxiv.org/abs/2604.26832), sections 4.1 to 4.3 and references, read there. The papers themselves were not opened |
| The feet of the bisectors tend to the equilateral shape (Ismailescu, Jacobs 2006) | D. Ismailescu, J. Jacobs, On sequences of nested triangles, Period. Math. Hungar. 53 (2006): search |
| Closed paths up to 100 degrees (Schwartz) and 112.3 degrees (Tokarsky, Garber, Marinov, Moore 2018) | [arXiv 1808.06667](https://arxiv.org/abs/1808.06667), abstract |
| For a right angle there is a closed path | R. Schwartz, [Obtuse Triangular Billiards II](https://www.math.brown.edu/reschwar/Papers/deg100.pdf): search |
| A closed path in every polygon, by contradiction | G. Forni, [arXiv 2606.10102](https://arxiv.org/abs/2606.10102), abstract, version 1 of June 2026. No independent confirmation was found |
| Artin 1927; the prediction for the share; Hooley's proof under a wider Riemann hypothesis | [Artin's conjecture on primitive roots](https://en.wikipedia.org/wiki/Artin%27s_conjecture_on_primitive_roots) |
| Infinitely many primes for every whole number other than $-1$ and the squares, October 2026, and the steps checked by a computer | an OpenAI preprint of 4 October 2026, "Primitive roots for every admissible integer base", through the Lean 4 project of [Yao Xu](https://github.com/cadamcat/artin-primitive-roots-lean4), whose page states the theorem and the axioms. The proof itself was not read, and the project was not run here |
| 37.7 of every hundred prime numbers up to 300 000 | counted here for the primes from 5 on: 0.3767 |

**Look again before this goes online:** everything under "Still open", above all Forni's argument and Artin's question.

## On trust

Used in the main line with a link to the library: the strong law of large numbers, for the share of the acute triangles in almost every sequence; the circle through the feet of the heights and the middles of the sides, and that the inner circle has at most half the radius of the outer one, for the sizes at the beginning; the signed area by the two parts; the height on the sphere of shapes; Morley's theorem and one angle from its proof. The area of a cap of the sphere is quoted from Archimedes without a link. Told as history or as news, and no argument leans on it: the feet of the bisectors for all triangles, everything under "Still open" but its task.

## Theorems

| Claim | Atom |
|---|---|
| Every triangle is the sum of two equilateral ones, and its area | `geo.shapes.parts` |
| The sphere of shapes and its height | `geo.shapes.sphere` |
| The averages of independent letters | `ana.measure.strong-law` |
| The circle through the feet and the middles; the inner circle is at most half as large | `geo.plane.euler-line`, `geo.triangles.euler-distance` |
| Morley's theorem, and the angles of the triangles beside the inner one | `geo.plane.morley`, `geo.plane.morley.proof-from-the-inside` |

`mathematics.yaml` lists the main further claims, without certificates. The text also proves consequences that are not listed there, for example that the shapes that return and the shapes that end with a right angle come close to every shape.

## Neighbours

The fourteen readings of `triangle` study one triangle at a time: its sides, centres, circles, thirds of angles, parts, and the sphere of all shapes. Repetition stands there in two problems only: `walk-the-sides` in `parts.two-that-run-round` (the part $t$ of each side, the two factors, and that the size of the smaller part divided by the size of the larger one stays the same) and `middles-again` in `rounds.crooked-quadrilateral` (the middles of the sides for more corners). The problem `x.geo.shapes.circle-points` in `sphere.three-darts` has the three points on a circle, too. The feet of the heights appear there as the three points that a point sees, and the four centres of the touching circles in a problem. The probability of an acute triangle is found there on the sphere, here on the other map, with three points on a circle.

## Checked, and not

`check.mjs` tests by numbers: the map, both steps on the angles and on drawn triangles, the directions, the four ways back, the resting place, the parallel sides, the words, both counts for $n \le 4$, the cuts of the sides, the numbers $s_n$ modulo $7$, the skaters and the half area for circles, the bisectors, the five steps back under "Your turn", the periods for $p = 5$ and $p = 7$, that the period of one triangle divides $\frac{p-1}2$ for $p = 11, 13, 17, 19, 23$, and that $-2$ has the full period $p - 1$ for 9792 of the 25995 prime numbers from 5 to 300 000, which is 37.7 of every hundred.
