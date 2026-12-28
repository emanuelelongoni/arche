# Notes on "Few points decide"

Written by Opus 5.6, 27 December 2026. Design: `helly`. Eight chapters.

## Sources

Opened on 27 December 2026, if nothing else is said. BK is the survey of Bárány and Kalai, [Helly-type problems](https://arxiv.org/abs/2108.08804).

| Sentence | Source |
|---|---|
| Helly 1913, published 1923; Radon 1921, König 1922 | [Helly's theorem](https://en.wikipedia.org/wiki/Helly%27s_theorem) |
| shot in the war, prisoner in Siberia, a seminar in the camp, back in Vienna in 1920 | [Eduard Helly](https://en.wikipedia.org/wiki/Eduard_Helly) |
| Jung 1901 | from memory; the page on Jung's theorem could not be opened |
| Kirchberger's dissertation of 1902, for approximation, older than Helly's theorem; sheep and goats are Watson's | [Kirchberger's theorem](https://en.wikipedia.org/wiki/Kirchberger%27s_theorem) |
| Doignon 1973 | BK, with its list of references |
| Hadwiger and Debrunner 1957; three out of four: between 3 and 9 nails | BK, section 2.6, from 2021. *Look again before it goes online* |
| 13 nails in 2001, 9 in 2020 | [McGinnis](https://arxiv.org/abs/2010.13195), abstract |
| Tverberg 1966 | [Radon's theorem](https://en.wikipedia.org/wiki/Radon%27s_theorem) |
| ten points, exactly 36 ways, conjectured to be the least | BK, conjecture 4.1 and figure 3. *Look again before it goes online* |

## Theorems

Atoms on the branch `claude/inquiry-uniform-fibres`. The statements of those with a star were read, the others were found by name. Whether each has a certificate was not looked up.

| Here | Atom |
|---|---|
| Two camps | `geo.convex.radon`* |
| Three at a time | `geo.convex.helly`* |
| a mix of three | `geo.convex.caratheodory`* |
| What holds the coin | `geo.helly.smallest-ball`*, `geo.helly.coin`* |
| One coin for all cases | `geo.helly.jung`* |
| The nearest point | `geo.convex-bodies.distance`, `geo.between.separation` |
| Three walls | `geo.helly.many-walls`*; the proof here is by the smallest coin that touches all sets, and needs one bounded set |
| three coins | `geo.helly.eg-three-discs`* |
| two proofs of the theorem | `geo.helly.two-ways`* |
| Infinitely many sets | `geo.convex.false-helly-infinite`* |
| gates | `x.geo.convex.transversal`* |
| the best line | `x.geo.helly.best-line`* |
| the median that fails | `geo.helly.false-half`* |
| A middle of a crowd, a vote | `geo.helly.middle`*, `x.geo.helly.vote`* |

No atom was found for: the gallery (a simple case of Krasnoselskii's theorem, with one picture for each wall), four at a time for whole points, the circle, the common little disc, the cookie cutter, the ropes, the sheep and goats, a vote that never comes to rest. Astra should look at these first, and there at "gallery", "simple" and "push".

On trust: nothing in the argument. In "Still open" the results are quoted.

The sentence after the five demands, that three demands and multipliers always suffice, follows from "Three walls" when the demands themselves keep both numbers within limits, since a wall before a half-plane is its own border.

## Checked, and not

`check.mjs` tests by numbers: pairs and moments for random visits, camps of random points, the smallest coin with its weights, the balance and the bound of $D/\sqrt3$, the three coins, walls for random positions of the four shapes, the five demands, rows of gates by threes and altogether, the best line for four points, both rooms with every pair and every three pictures, a third for random crowds, the two groups with one alone, the vote among three groups, four and five whole points, random sets of whole points by fours, and the corners of a square with two colours.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. All nine pieces were used by a script at both sizes, and looked at after use. Nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
