# Notes on "Two sheets"

Written by Opus 5.6, 29 December 2026. Design: `plane-motions`.

## Sources

Opened on 29 December 2026, unless marked "search" (then only the extract of a search was seen).

| Sentence | Source |
|---|---|
| Glass, 1969, dots on dots, and his interest in the eye | [abstract](https://ui.adsabs.harvard.edu/abs/1969Natur.223..578G/abstract), search |
| Gamow's treasure, 1947, a gallows, complex numbers | [Physics Forums](https://www.physicsforums.com/threads/finding-treasure-with-a-gallows-two-trees.189048/) and other pages, search. The book was not opened |
| Hjelmslev's theorem on two lines | [Wikipedia](https://en.wikipedia.org/wiki/Hjelmslev%27s_theorem) |
| Morley 1899; Connes 1998; false on the ball | [Wikipedia](https://en.wikipedia.org/wiki/Morley%27s_trisector_theorem) |
| Beckman and Quarles 1953; the line; rational points, dimensions up to four and from five on | [Wikipedia](https://en.wikipedia.org/wiki/Beckman%E2%80%93Quarles_theorem) |
| Euler 1775 | [Wikipedia, Euler's rotation theorem](https://en.wikipedia.org/wiki/Euler%27s_rotation_theorem) |
| Mozzi 1763, Chasles 1830 | [Wikipedia, Chasles' theorem](https://en.wikipedia.org/wiki/Chasles%27_theorem_(kinematics)) |
| Alpha helix: 100 degrees and 0.15 nm for each step; Pauling, Corey, Branson | [Wikipedia, Alpha helix](https://en.wikipedia.org/wiki/Alpha_helix) |
| Apollo 11 and its corner cubes | [ILRS](https://ilrs.gsfc.nasa.gov/missions/satellite_missions/current_missions/ap11_reflector.html), search; [Wikipedia, Retroreflector](https://en.wikipedia.org/wiki/Retroreflector) |
| Homometric crystals | [Wikipedia](https://en.wikipedia.org/wiki/Homometric_structures) |
| Mazur and Ulam | [Wikipedia](https://en.wikipedia.org/wiki/Mazur%E2%80%93Ulam_theorem) |
| Five colours are not enough, September 2026 | [OpenAI's list, 158](https://github.com/openai/math/blob/main/CONTENTS.md). Not peer reviewed as far as we know |
| De Grey 2018 | told in `colouring` |
| Gerver 1992, Baek 2024 | [arXiv 2411.19826](https://arxiv.org/abs/2411.19826), abstract; the year 1992 search |
| Sofas in space | [arXiv 2610.14050](https://arxiv.org/abs/2610.14050) and [2610.14051](https://arxiv.org/abs/2610.14051), abstracts: between 1.8558 and 3.4083 for one corridor |
| The list of a ruler's distances: complexity not known | [an article of 2025](https://pmc.ncbi.nlm.nih.gov/articles/PMC11698667/), conclusion |

**Look again before this goes online:** "Still open", all three paragraphs.

## Theorems

| Here | Atom | |
|---|---|---|
| Three dots; Three mirrors | `geo.motions.congruence` | parts (b) and (c), dimension two |
| Bisector | `geo.motions.bisector` | same |
| Four kinds | `grp.zoo.euclidean-plane-classification` | same; the proof here is by mirrors |
| Two mirrors; Angles add up; line of midpoints; fold, fractions, squeeze; screws; lists without names; streets | no atom found | in `mathematics.yaml` |
| The brooch | `geo.plane.finite-group` tells the finite case | the shift is in the reading `dev.geo.motions.centre.impossible-brooch` |
| Morley | `geo.plane.morley` | same statement. The identity of Connes in this form has no atom |

Told as history, and no argument leans on it: Mazur and Ulam, rational points from dimension five on, the numbers of colours, the sofa.

## Checked, and not

`check.mjs` tests by numbers: two and three mirrors, the midpoints, the added angles with the centre, the brooch, the treasure and its side, Morley, the identity of Connes for general complex numbers, the four squares, the small copy, the rods, the odd denominators up to 300, the screw, both lists without names, all rulers up to the length 11, and the eight maps for the streets among matrices with entries in halves.

No certificate, no independent review. Chromium only.
