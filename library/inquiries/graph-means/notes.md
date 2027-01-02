# Notes on "Four cubes"

Written by Opus 5.6, 2 January 2027. Design: `graph-means`.

## Sources

Opened on 2 January 2027.

| Sentence | Source | Read |
|---|---|---|
| 41 472 towers, twelve million boxes, 1967 | [Instant Insanity](https://en.wikipedia.org/wiki/Instant_Insanity) | page. The four cubes in the text are our own, found by a search for cubes with one solution |
| Lekkerkerker and Boland 1962 | [Interval graph](https://en.wikipedia.org/wiki/Interval_graph) | page. The library follows an idea of Claude Berge, told here with our own people and times |
| Feld 1991 | [Friendship paradox](https://en.wikipedia.org/wiki/Friendship_paradox) | page |
| Havel 1955, Hakimi 1962 | [Havel–Hakimi algorithm](https://en.wikipedia.org/wiki/Havel%E2%80%93Hakimi_algorithm) | page |
| Babai 2015, Helfgott 2017 | [Graph isomorphism problem](https://en.wikipedia.org/wiki/Graph_isomorphism_problem) | page |
| Robbins 1939 | [Robbins' theorem](https://en.wikipedia.org/wiki/Robbins%27_theorem) | page |
| Kelly 1957, Ulam 1960, McKay up to 13 points | [Graph Reconstruction Conjecture](https://mathworld.wolfram.com/GraphReconstructionConjecture.html) | page |
| Interval graphs and their cards | [arXiv 2504.02353](https://arxiv.org/abs/2504.02353) | abstract. A preprint |
| Four pegs: Bousch 2014, method of 1941 | [Tower of Hanoi](https://en.wikipedia.org/wiki/Tower_of_Hanoi) | page |
| Five pegs open | [arXiv 2605.20243](https://arxiv.org/abs/2605.20243) | as a search gave it |

That rounds of talking suffice for most graphs, and that large graphs made by coins mostly have no symmetry, is common knowledge (Babai, Erdős and Selkow; Erdős and Rényi), not opened. No argument uses it.

## Theorems

| In the text | Atom | Comparison |
|---|---|---|
| A graph is a relation; matchings of points | `comb.walks.maps` | linked |
| Sum of the numbers of neighbours | `comb.count.handshake` | linked |
| The same numbers, different graphs | `comb.graphs.false-degrees` | linked |
| The graph of the coins | `logic.models.random-graph` | linked; proved in the text, too, in two tasks. The atom holds both, so the law has no claim of its own |
| Closed walk along all lines | `comb.graphs.eulerian` | linked |

Everything else that no atom was found to hold is in `mathematics.yaml`.

Nothing is marked *On trust*. Lekkerkerker and Boland, Babai and "Still open" are history with sources.

Left to others on purpose: the bridges, trees, cheapest nets, colours on two sides (readings of this design), colouring maps (`colouring`), pairs (`matching-c`), six people (`ramsey`).

## Sentences that date

"Still open": both parts, and the lines on comparing two graphs quickly.

## Checked, and not

`check.mjs` goes through all choices of lines of the cubes, all rings of four among the seven people, all graphs with four points against random stretches of time, the maps of the tower up to five discs, all lists of five numbers, all graphs with three, four and five points for the cards, for symmetry and for the company, and the digits. No one but the writer has read the proofs, and no claim has a certificate yet.
