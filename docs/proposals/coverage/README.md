# Archē against a whole BSc and MSc

**Status: 25 December 2026. Written by Opus 5.6 on the owner's question whether all topics of a BSc and an MSc at top departments are covered, from level 0 to level 6. The choice of topics, the matching and the ranking are Opus 5.6's. Nobody else has reviewed them, and the owner has not ruled on them.**

## The answer

No. As atoms the library holds most of it; as something to read it does not. Of 97 topics of a BSc, 16 have all the readings that the plan gives them, 14 are begun, and 62 have atoms and an outline but no reading. Of 79 topics of an MSc none is complete, 5 are begun and 62 are outlines with atoms. The rest are listed below.

So there are two different kinds of work. Most topics need **designs and readings, not new mathematics**. A smaller number need **atoms first**, and nearly all of these are what departments call applied: numerical mathematics, statistics, differential equations as methods, fluids, finance.

[table.md](table.md) has a line for every topic, and it is made from the plan and the library, so it can be made again:

```sh
python3 docs/proposals/coverage/build.py --write
```

## What was compared

| Department | Source | Courses |
|---|---|---|
| Cambridge, BSc (C) | [Schedules of the Mathematical Tripos 2026–27](https://www.maths.cam.ac.uk/undergrad/files/schedules.pdf), Parts IA, IB and II: every course with its list of topics | about 60 |
| Cambridge, MSc (P3) | [Guide to Courses of Part III, 2026–27](https://www.maths.cam.ac.uk/postgrad/part-iii/part-iii-guide-courses): the titles by subject; the descriptions of single courses were not read | about 80 |
| Oxford, BSc and MSc (O) | [Course pages 2026–27](https://courses.maths.ox.ac.uk/course/index.php?categoryid=947), Prelims and Parts A, B and C. Synopses of about 35 courses were read, the others only by title | about 120 |
| MIT (M) | [Subject listing 18](https://catalog.mit.edu/subjects/18/), undergraduate and graduate, by title; some descriptions were read | about 150 |

A topic is roughly what one course, or half of one, is about. A topic is called BSc if one of these departments teaches it in the first three years, so some are harder than elsewhere. Seminars, projects, astrophysics and courses on current research are left out, and so are quantum field theory and string theory. Not compared: Paris, Zurich, Bonn, Princeton, Moscow. They would add emphasis rather than topics, but that is a guess.

## How to read the table

- **Atoms** counts statements and definitions whose names match patterns written by hand in [topics.txt](topics.txt). It shows size, not completeness.
- **Designed** and **Outline only** name the inquiries of [the plan](../levels/README.md) that carry the topic.
- **Readings written** counts all the readings of those inquiries.
- **State**: *written* means that each reading of these inquiries is written; *in part*, that some are written or an inquiry is designed; *outline*, neither. *Outline without atoms* and *atoms without a place* say what they say.
- **Missing as mathematics** names what a syllabus asks for and a search of the library did not find. The search was by words, so a statement may be there under a name nobody would expect. Search again before you write.

"Written" says nothing about quality or review. All atoms are drafts, and most readings have had no independent review.

## Level by level

| Level | Unit | State |
|---|---|---|
| 0 | Atoms, and full pages for the most used | The atoms cover most topics. Full pages are few, and four lanes are writing them |
| 1 | Readings | 364 of 1,510 that the plan names. Probability, dynamics, computation and the mathematics of nature have none |
| 2 | Inquiries | 431, of which 83 are designed |
| 3 | Treatises | 101. A few trial pages that tell something of their own; the owner has not ruled on all of them |
| 4 | Subjects | 16 trees, one trial page |
| 5 | Arcs | 15, as outlines |
| 6 | The atlas | the map only |

The levels above 1 are made of the readings below them, so they cannot be complete before the readings are.

## Places that were missing

This comparison added 29 inquiries with 66 readings to the plan, as outlines: a question, the atoms that exist, and the statements to be written. They stand in seven new treatises at the end of the unit files.

| Treatise | Inquiries |
|---|---|
| Analysis: *When no formula helps* | second-order, two-ends, to-algebra, large-parameter, thin-layers, cheapest-heap, solitons |
| Computation: *Calculating with real numbers* | large-systems, small-steps, grid, finite-pieces |
| Probability: *Models drawn from data* | straight-line, chance-as-answer, fair-price, driven-by-noise |
| Groups: *Groups one can move in smoothly* | at-the-identity, compact-groups, maximal-tori, polynomial-groups |
| Algebras: *Algebras that move* | deform-product, loops-of-symmetry |
| Topology: *Shapes in data, in dimension three, and after suspending* | persist, three-dim, suspend-for-ever |
| Geometry: *Spaces with a form, spaces over the complex numbers* | phase-space, harmonic-forms, coherent, curves-on-surface, points-and-holes |

Vector calculus, the first differential equations and fluids belong to the thread on physics. Without a place even now: microlocal analysis, representations of non-compact Lie groups, Schramm–Loewner evolutions, time series.

## The gaps in order

The order asks three things: how many other topics wait for it, whether every department teaches it early, and whether anybody has it already.

1. **What continuity forces, and limits of functions.** First year everywhere. All atoms exist, and no design. *Continuity* and *function-limits*.
2. **The second derivative in several variables, inverse and implicit functions.** First and second year everywhere. *second-order* and *implicit*.
3. **Measure and integral.** All of probability, functional analysis and Fourier analysis waits for it. All atoms exist. *measure*, *limit-integral*, *averages*.
4. **Statistics.** The largest gap of the BSc: linear models and confidence have neither atoms nor designs.
5. **Numerical mathematics.** Two courses and the computing projects at Cambridge, four courses at Oxford; Archē has a dozen atoms.
6. **Functional analysis and the classical equations.** Heat, waves and the potential, with boundary problems, on well-stocked atoms.
7. **Homology and manifolds.** The door to two thirds of the geometry in an MSc.
8. **Compact and Lie groups.** The atoms on compact groups are there and nobody had asked their question.
9. **Commutative algebra, varieties and curves**, after the lanes on rings.
10. **Number fields and the zeta function**, after the lane on numbers.
11. **Asymptotics, singular perturbation, special functions.**
12. The rest of the MSc: symplectic and complex geometry, coherent sheaves, three-manifolds, stable homotopy, algebraic groups, transport.

## Lanes

Each lane designs its inquiries, writes the missing atoms with Lean certificates, and then writes the readings, from the first inquiry to the last. The rules are those of [the next designs](../../commissions/next-designs/README.md) and of [the first readings](../../commissions/first-readings/README.md). Lanes n1 to n14 stay as they are; none of these touches them.

| Lane | Inquiries, in order | Unit file |
|---|---|---|
| c1 analysis, first | continuity, second-order, implicit, function-limits | 10-analysis (taken by the writer of this file) |
| c2 measure | measure, limit-integral, averages | 10-analysis |
| c3 statistics | statistics, straight-line, chance-as-answer | 13-probability, after the first inquiry of n12 |
| c4 numerical mathematics | large-systems with `numerics`, small-steps, grid, finite-pieces | 15-computation, and `numerics` in 02-linear |
| c5 equations and operators | two-ends, heat-wave, to-algebra, large-parameter, thin-layers; then banach, compact-operators, distributions | 10-analysis |
| c6 homology and manifolds | homology, euler, surfaces, manifolds, cohomology | 08-topology |
| c7 smooth groups | compact-groups, at-the-identity, maximal-tori | 01-groups |
| c8 varieties | integral, nullstellensatz, varieties-dict, bezout, dimension-ring | 03-rings, 09-geometry |
| c9 number fields | ideals, cyclotomic, pnt, padic-analysis | 11-numbers |
| c10 noise in time | brownian, driven-by-noise, fair-price | 13-probability, after n12 and c2 |

Start c2, c3 and c4 first. c10 and the second half of c5 lean on c2; c6 and c7 can start at any time; c8 and c9 are better after n1, n3 and n5.
