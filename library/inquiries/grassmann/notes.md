# Notes on "Hold still"

Written by Opus 5.6, 30 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3661. No certificate has been written for the claims in `mathematics.yaml`.

## What it adds

The readings `dev.lin.wedge.*` say what a product of vectors is, when a sum of two such products is one again, and why four general lines have two common transversals over the complex numbers, while over the real numbers there may be none. The readings `dev.lin.skew.*` treat alternating forms. This page asks what the same six numbers say about a thing that moves. New are the plate and the block on rods, the screw as the third kind of motion, the calculation for the edges of a cube with the twelve choices that leave nothing but a screw, the four rods for which the number of common lines changes with one slider, loads as the other side of the same table, the platform with its four planes, the proof that a held block is held near its place, with the middle of two positions and without calculus, and the plate that cannot move and is not held.

Beside other pages: the atoms `geo.rigidity.*` treat points joined by rods, count them in the plane and show that the count fails in space. Here whole blocks stand on rods, and the page links to them only at its end. The long page `extensions-modules` has screws as motions that carry a column to itself. Here a screw is a velocity.

The law on the screw is the last problem of `dev.lin.wedge.sums.two-ropes`, there for a system of forces, and the page says so. The argument for at most two lines is close to the one in `dev.lin.wedge.four.edges-of-a-cube`; here it is about two motions and not about four lines.

## Sources

Opened on 30 December 2026, except where it says otherwise.

| Sentence | Source |
|---|---|
| Gough in 1954, tyres, flight simulators | [Wikipedia, Stewart platform](https://en.wikipedia.org/wiki/Stewart_platform) |
| Mozzi in 1763, the axis of Mozzi | [Wikipedia, Chasles' theorem (kinematics)](https://en.wikipedia.org/wiki/Chasles%27_theorem_(kinematics)) |
| Kelvin and Maxwell, six points of contact | [Wikipedia, Kinematic coupling](https://en.wikipedia.org/wiki/Kinematic_coupling) |
| Tay's theorem of 1984, and that the count for joints in space is an open problem | [arXiv 2410.00317](https://arxiv.org/abs/2410.00317) |

That the platform is loose exactly if four planes have a common point, perhaps at infinity, is known. A search showed it in papers on the octahedral manipulator; the paper itself could not be opened. The proof in the text was written for this page, and so was the calculation for the cube.

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| Two lines meet exactly if one linear equation holds | reading `dev.lin.wedge.sums.two-ropes` | linked, and proved again in the text for turns and rods |
| At most two lines meet four lines in general | reading `dev.lin.wedge.four.edges-of-a-cube` | linked; the law "Four rods" is proved in the text |
| Counting rods and joints in the plane, and in space | `geo.rigidity.laman`, `geo.rigidity.false-spatial-count` | cited |

The laws of the page were not found as atoms in this form and stand in `mathematics.yaml`.

## On trust

What is said about history, Tay's theorem and the open problem is told with its sources. The numbers $924$, $500$, $424$, $412$ and $12$ come from a calculation of all cases, which `check.mjs` repeats. No other argument uses them.

## Checked, and not

`check.mjs` tests by calculation: the equation of a rod against velocities, the law on turns and rods and the axis of a screw for random lines, all choices of six and of nine edges of the cube, the two blocks of chapters 3 and 4, the four rods for $41$ values of $c$ (that they are independent for every $c$ is proved in the text), the legs of the table, that the twelve choices with only a screw are six axes with two senses each, two rods through a point and two in a plane with it, the determinant of the platform against the four planes for random triangles, the quarter turn for two sizes, that opposite numbering is loose in every position, that the twelve are one block up to the symmetries of the cube, the screw that is left at $90$ degrees, rods that are all alike, the middle of two positions, and the play of the two plates. The general theorems are proved in the text and not tested.

An Opus 5.6 subagent that had not written the page rederived every law, task, answer and claim. It found $11$ serious points, none in the main theorems. Among them were a missing condition on the numbering of the platform, a turn that could be $0$, two sentences that forgot parallel lines, a wrong comparison with a staircase, and two pieces that did not show what the text says. A second subagent read the page as a student, from pictures, and named $52$ places. Both lists were worked in. Three pieces were added: the blocks of chapters $3$ and $4$, and a block that moves along its screw. The first reader read all changed passages again and found three wrong sentences and nine that were unclear. They were corrected, mostly with its own words, and not read again.
