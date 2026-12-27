# Archē against a whole BSc and MSc

**Status: 26 December 2026. Written by Opus 5.6 on the owner's question whether all topics of a BSc and an MSc at top departments are covered, from level 0 to level 6. The choice of topics, the matching and the ranking are Opus 5.6's. Nobody else has reviewed them, and the owner has not ruled on them.**

This folder keeps the result of that comparison. It is a map of what is there and what is missing, and not a promise to fill it.

| To find | Look in |
|---|---|
| Every topic, 97 of a BSc and 79 of an MSc, with where it is taught, its atoms, its inquiries, how many readings are written, and what is missing | [table.md](table.md) |
| The most important gaps, in the order in which to close them | [The gaps in order](#the-gaps-in-order) |
| Who works on what, and what nobody has begun | [Lanes](#lanes) |
| What is written and waits for review | [Written, but not in these numbers](#written-but-not-in-these-numbers) |
| What the comparison and the first lane taught | [What we learned](#what-we-learned) |

## The answer

No. As atoms the library holds most of it; as something to read it does not. The plan grows as inquiries are designed, so a topic can lose the state *written* without losing a reading.

| Stage | Topics | All planned readings written | Begun or designed | Outline with atoms | Outline without atoms, or atoms without a place | Nothing |
|---|---:|---:|---:|---:|---:|---:|
| BSc, 25 December | 97 | 16 | 14 | 62 | 4 | 1 |
| BSc, 27 December | 97 | 19 | 44 | 29 | 4 | 1 |
| MSc, 25 December | 79 | 0 | 5 | 62 | 8 | 4 |
| MSc, 27 December | 79 | 0 | 17 | 50 | 8 | 4 |

Most of the change in two days is designs, not readings. The three topics of the BSc that are new under *written* are continuity on an interval, the second order in several variables, and inverse and implicit functions with Lagrange multipliers. The last two came with the pull request that brought this update, #2169. All their claims and drills are certified, and their texts are not reviewed yet.

So there are two different kinds of work. Most topics need **designs and readings, not new mathematics**. A smaller number need **atoms first**, and nearly all of these are what departments call applied: statistics, differential equations as methods, fluids, finance, and the later parts of numerical mathematics.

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

| Level | Unit | State on the base branch, 26 December 2026 |
|---|---|---|
| 0 | Atoms, and full pages for the most used | The atoms cover most topics. 46 full pages |
| 1 | Readings | 424 of 1,828 that the plan names |
| 2 | Inquiries | 431, of which 183 are designed |
| 3 | Treatises | 101 planned. Fifteen pages that tell something of their own, on `main` |
| 4 | Subjects | 16 trees. Pages for groups and linear algebra on `main`, one for analysis on #2160 |
| 5 | Arcs | 15 planned. One page on `main`, a second on #2160 |
| 6 | The atlas | the map, and one page on `main` |

The levels above 1 are made of the readings below them, so they cannot be complete before the readings are.

## Written, but not in these numbers

These pull requests stay open until GPT-6.3 Astra has certified and reviewed them. The table counts only what is on the branch where it was made, so their readings are missing in it. After they are merged, run `build.py` again.

| Pull request | Holds |
|---|---|
| #1709 | seventeen readings on normal forms, quadratic forms and the exponential |
| #1716 | statistics: three designs, 63 atoms, twelve readings |
| #1718 | first differential equations: 42 atoms, three readings, with the physics course |
| #1719 | eleven readings on complex analysis and Fourier theory, three designs |
| #1724 | numerical mathematics: eleven readings, 37 atoms on motions in steps |
| #2164 | measure and integration, second round, in progress |
| #2173 | four readings on motions held at both ends |

## Places that were missing

This comparison added 29 inquiries with 66 readings to the plan, as outlines: a question, the atoms that exist, and the statements to be written. They stand in seven new treatises at the end of the unit files.

| Treatise | Inquiries |
|---|---|
| Analysis: *When no formula helps* | second-order, two-ends, to-algebra, large-parameter, thin-layers, cheapest-heap, solitons |
| Computation: *Calculating with real numbers* | numerics, small-steps, grid, finite-pieces |
| Probability: *Models drawn from data* | straight-line, chance-as-answer, fair-price, driven-by-noise |
| Groups: *Groups one can move in smoothly* | at-the-identity, compact-groups, maximal-tori, polynomial-groups |
| Algebras: *Algebras that move* | deform-product, loops-of-symmetry |
| Topology: *Shapes in data, in dimension three, and after suspending* | persist, three-dim, suspend-for-ever |
| Geometry: *Spaces with a form, spaces over the complex numbers* | phase-space, harmonic-forms, coherent, curves-on-surface, points-and-holes |

Vector calculus, the first differential equations and fluids belong to the thread on physics. Without a place even now: microlocal analysis, representations of non-compact Lie groups, Schramm–Loewner evolutions, time series.

## The gaps in order

This is the order of 25 December, with what has happened since in italics. The order asks three things: how many other topics wait for it, whether every department teaches it early, and whether anybody has it already.

1. **What continuity forces, and limits of functions.** First year everywhere. All atoms exist, and no design. *Continuity* and *function-limits*. *Continuity is written, certified and reviewed. function-limits is open.*
2. **The second derivative in several variables, inverse and implicit functions.** First and second year everywhere. *second-order* and *implicit*. *Written, #2169.*
3. **Measure and integral.** All of probability, functional analysis and Fourier analysis waits for it. All atoms exist. *measure*, *limit-integral*, *averages*. *Designed; three readings in, more in progress.*
4. **Statistics.** The largest gap of the BSc: linear models and confidence have neither atoms nor designs. *Written, #1716.*
5. **Numerical mathematics.** Two courses and the computing projects at Cambridge, four courses at Oxford; Archē has a dozen atoms. *Half written, #1724. grid and finite-pieces are open.*
6. **Functional analysis and the classical equations.** Heat, waves and the potential, with boundary problems, on well-stocked atoms. *Begun with two-ends, #2173.*
7. **Homology and manifolds.** The door to two thirds of the geometry in an MSc. *homology is designed.*
8. **Compact and Lie groups.** The atoms on compact groups are there and nobody had asked their question.
9. **Commutative algebra, varieties and curves**, after the lanes on rings.
10. **Number fields and the zeta function**, after the lane on numbers.
11. **Asymptotics, singular perturbation, special functions.**
12. The rest of the MSc: symplectic and complex geometry, coherent sheaves, three-manifolds, stable homotopy, algebraic groups, transport.

## Lanes

Each lane designs its inquiries, writes the missing atoms with Lean certificates, and then writes the readings, from the first inquiry to the last. The rules are those of [the next designs](../../commissions/next-designs/README.md) and of [the first readings](../../commissions/first-readings/README.md). Lanes n1 to n14 stay as they are; none of these touches them.

| Lane | Inquiries, in order | Unit file | State |
|---|---|---|---|
| c1 analysis, first | continuity, second-order, implicit, function-limits | 10-analysis | The first three are written. **Open: `function-limits`**, two readings. Look first at what the inquiry `exchange` already teaches |
| c2 measure | measure, limit-integral, averages | 10-analysis | In progress, #2164 |
| c3 statistics | statistics, straight-line, chance-as-answer | 13-probability | Written, #1716 |
| c4 numerical mathematics | numerics (it took in `large-systems`), small-steps, grid, finite-pieces | 15-computation | The first two are written, #1724. **Open: `grid`, `finite-pieces`** |
| c5 equations and operators | two-ends, heat-wave, to-algebra, large-parameter, thin-layers; then banach, compact-operators, distributions | 10-analysis | In progress; two-ends on #2173 |
| c6 homology and manifolds | homology, euler, surfaces, manifolds, cohomology | 08-topology | In progress; homology is designed |
| c7 smooth groups | compact-groups, at-the-identity, maximal-tori | 01-groups | **Not begun** |
| c8 varieties | integral, nullstellensatz, varieties-dict, bezout, dimension-ring | 03-rings, 09-geometry | **Not begun** |
| c9 number fields | ideals, cyclotomic, pnt, padic-analysis | 11-numbers | **Not begun** |
| c10 noise in time | brownian, driven-by-noise, fair-price | 13-probability | **Not begun**; needs c2 and the designs n12 |

c7 can start at any time. c8 and c9 are better after the designs n1, n3 and n5. The second half of c5 leans on c2. The tracker is issue #1645.

## What we learned

- **The gap is one of explanation.** For most topics the statements and proofs were there. What was missing was the question that makes somebody want them, and an order in which to meet them.
- **A plan by questions misses whole courses.** The plan was drawn from the library, so it had no place for what the library lacked: statistics, numerical mathematics, symplectic geometry, asymptotics. Only the comparison with published syllabuses showed this. It should be repeated when a field is added.
- **Design sharpens a gap.** The comparison said that the second derivative in several variables was missing. The designs turned this into four theorems and two false claims with their counterexamples, and a search by words had not shown that Lagrange's condition was there for one condition only. So the column *Missing as mathematics* is a lower bound.
- **One gap still shows inside written pages.** No reading explains the Euler characteristic, so the page on peaks, passes and pits takes a part of it on trust. The inquiry `euler` in lane c6 closes this.
- **What a review finds is mostly in the prose.** On the four pages on continuity GPT-6.3 Astra's findings were mostly about end points, single points, orientation and captions, and not about the theorems.

## Keeping it current

1. When an inquiry is designed or a reading is merged, run `build.py --write`. It reads the plan and the library.
2. When atoms close a gap, edit the last two columns of the topic in [topics.txt](topics.txt).
3. The tables in this file are written by hand. Change them, with their date, when a lane begins or ends.
