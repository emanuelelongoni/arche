# Notes on "One colour more"

Written by Opus 5.6, 27 December 2026. Design: `colouring`.

## Sources

Looked up on 27 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Gallai, Hasse, Roy, Vitaver, in the nineteen-sixties | [Gallai–Hasse–Roy–Vitaver theorem](https://en.wikipedia.org/wiki/Gallai%E2%80%93Hasse%E2%80%93Roy%E2%80%93Vitaver_theorem) | page |
| Birkhoff 1912, for maps, with the hope for four colours; Stanley 1973 | [Chromatic polynomial](https://en.wikipedia.org/wiki/Chromatic_polynomial) | page |
| Erdős 1959, by chance | [Graph theory and probability](https://doi.org/10.4153/cjm-1959-003-9); atom `comb.graphs.girth`, and its proof with dice | the record of the paper, for the year; the atom |
| Katona 1972; Erdős, Ko, Rado 1938 and 1961 | [Erdős–Ko–Rado theorem](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ko%E2%80%93Rado_theorem) | page |
| Kneser 1955, Lovász 1978 with topology, Matoušek 2004 with words | [Kneser graph](https://en.wikipedia.org/wiki/Kneser_graph) | page |
| Hajós 1961; the question of Mansfield and Welsh | [Hajós construction](https://en.wikipedia.org/wiki/Haj%C3%B3s_construction) | page |
| Short plans and short proofs in logic, 1995 | [Pitassi and Urquhart](https://doi.org/10.1137/S089548019224024X) | abstract |
| Appel and Haken 1976 | [Four color theorem](https://en.wikipedia.org/wiki/Four_color_theorem) | page |
| Hedetniemi 1966, true up to four colours, Shitov 2019, three pages | [Shitov](https://arxiv.org/abs/1905.02167), [Hedetniemi's conjecture](https://en.wikipedia.org/wiki/Hedetniemi%27s_conjecture) | paper, introduction; page |
| Four colours for the pairs, August 2026; a gap, and five after a repair | [Raanes](https://arxiv.org/abs/2608.07818), only the first version is there; [Zeiss](https://arxiv.org/abs/2610.41977), section 3.1 and footnote 2; [abstract of a talk by Raanes, 19 November](https://math.osu.edu/events/combinatorics-seminar-steven-raanes), which says five | preprints, not refereed as far as seen; the repair itself is not written out anywhere that we found. Read on 28 December 2026. **This will date** |
| The plane: four to seven since 1950, five in 2018 | [de Grey](https://arxiv.org/abs/1804.02385) | paper, introduction |
| The plane: five are not enough, 2026 | [OpenAI, 23 September 2026](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf), introduction (no finite graph is displayed); [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/158.md); checked by us, `library/evidence/outside-lean/EuclideanFiveColor.lean` | the statement in Lean. No refereed version seen. **This will date** |
| The plane: not five | [OpenAI, 23 September 2026](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf) | paper, introduction. A paper on arXiv ([2611.14131](https://arxiv.org/abs/2611.14131)) uses the result. No independent confirmation was found, so the text says "if its proof is right" |
| Burr 1980, and $O(k \log k)$ in 2026 | [Fan, Lu, Chen](https://arxiv.org/abs/2609.18175) | preprint, introduction |

Left out for want of an opened paper: how many of $n$ coins can always be chosen so that no two touch.

## Theorems

The statements of the atoms on the branch `claude/inquiry-uniform-fibres` marked with a star were read again for this comparison. The others are named by the design. No Lean certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| The order in which one paints; four colours for coins | `comb.colours.order`, `comb.colours.coins` | the same claim |
| Nineteen coins | `comb.colours.eg-ring-of-coins`* | the same coins |
| Easy ones first | `x.comb.colours.easy-first` | the same tree |
| A drive through all | `comb.colours.redei` | the same |
| Colours are a length | `comb.chromatic.gallai-roy`* | the same |
| Work that has to wait | `comb.colours.comparability` | the same, told with days |
| One polynomial, a line taken away | `comb.graphs.chromatic-polynomial` | the same |
| The ring | `x.comb.chromatic.cycle` | the same |
| Minus one colour | `comb.chromatic.reciprocity` | only the case $q = -1$ |
| Fourteen fields | `comb.colours.regions` | the same, drawn flat |
| Tickets | `comb.colours.tickets` | the same |
| A station at every point | no atom | |
| Every small part is harmless | `comb.graphs.girth` is stronger | here another proof, with explicit graphs: the arrows of a graph, repeated, and closed walks of which the turns are struck out. No atom |
| The box of Anna is a largest one | `comb.order.erdos-ko-rado` | the bound only |
| Boxes rented by time | no atom | |
| Too few labels | `geo.discrete.tucker`* | the case of the first subdivision, in words, with a proof by counting ladders |
| The number of boxes | `geo.discrete.kneser`* | the same; there a proof on the sphere, here with words |
| Every reason can be built | no atom | |
| Three kinds of court | `x.comb.colours.two-kinds` | the same idea with three kinds |
| No three friends | `x.comb.colours.root` | the same idea |

New for the library: the station at every point, the odd rings among the journeys, renting boxes, the count of mixed ladders, the theorem of Hajós. They need a certificate before anything goes online.

Quoted without proof as well: four colours for maps, the results on pairs, and what stands under "Still open".

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `comb.graphs.girth`.

## Checked, and not

`check.mjs` tests on the code of the pieces: the nineteen coins (no overlap, four colours, three as soon as any one is left out), the longest drives over all directions of four towns, the polynomials of eight graphs against a count, at $q = 0, 1, 2, 3$ and at $-1$, the fourteen fields, the tickets up to nine stations, the shortest odd closed walk for journeys of one to four stations, the striking out of turns, the numbers of boxes for five small cases, the parity of the mixed ladders for up to four letters with labels by chance, that two numbers never suffice for three letters (all labellings), the labels made from boxes, and the rules on 60 chains of steps.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. Every piece was used by the shared script and by one of my own, partly with the keyboard, and no height changed. In the piece with the rules lines can cross, and then the shared script reports that one line lies over another. Safari, Firefox and a real phone were not tried. No proof has been compared with a certificate, and nobody has reviewed the mathematics independently.
