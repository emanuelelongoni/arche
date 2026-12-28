# Notes on "All in one row"

Written by Opus 5.6, 27 December 2026. `share-secret` already tells the difference between checking and finding, the colouring of a net that is shown without being given away, and the splitting of numbers. So the main examples here are others: dominoes, guests in a row, cards with wishes, and a jigsaw.

## Sources

Opened on 27 December 2026. Mostly encyclopedias. Of the original papers only the three from arXiv and the one on DNA were opened.

| Sentence | Source |
|---|---|
| Pieces of DNA as dominoes, 2001 | [Pevzner, Tang, Waterman](https://pmc.ncbi.nlm.nih.gov/articles/PMC55524/) |
| Euler 1736, Hierholzer 1873 after his death | [Eulerian path](https://en.wikipedia.org/wiki/Eulerian_path) |
| Bellman, Held and Karp 1962 | [Held–Karp algorithm](https://en.wikipedia.org/wiki/Held%E2%80%93Karp_algorithm) |
| Gödel's letter of 20 March 1956 | [The letter, translated](https://rjlipton.com/the-gdel-letter/) |
| Cook 1971, Levin 1973 | [Cook–Levin theorem](https://en.wikipedia.org/wiki/Cook%E2%80%93Levin_theorem) |
| Karp's list, 1972 | [Karp's 21 problems](https://en.wikipedia.org/wiki/Karp%27s_21_NP-complete_problems) |
| 4.267, calculated by physicists | [Parisi](https://arxiv.org/abs/cs/0308010) |
| Beyond this value nearly all fail | [Achlioptas and Vorobyev](https://arxiv.org/abs/2611.40512), a preprint of 30 November 2026 with the bound 4.26678… |
| Two wishes, the change at one card for each guest | [2-satisfiability](https://en.wikipedia.org/wiki/2-satisfiability) |
| Hartmanis and Stearns 1965 | [Time hierarchy theorem](https://en.wikipedia.org/wiki/Time_hierarchy_theorem) |
| Baker, Gill, Solovay 1975 | [Oracle machine](https://en.wikipedia.org/wiki/Oracle_machine) |
| Ladner 1975 | [P versus NP problem](https://en.wikipedia.org/wiki/P_versus_NP_problem) |
| The prize, not awarded | [Clay Mathematics Institute](https://www.claymath.org/millennium/p-vs-np/), [pequalsnp.app](https://pequalsnp.app/) of 26 November 2026 |
| Babai | [Graph isomorphism problem](https://en.wikipedia.org/wiki/Graph_isomorphism_problem) |

Left out on purpose: claims of October 2026 that three wishes can be decided in 2 to the power o(n) steps, which Wikipedia calls not yet reviewed, and other claims of November 2026 on neighbouring questions. None of them touches the sentence that no fast method is known. The sentences "nobody knows" should be looked at again before the page goes online.

## Theorems

These have an atom in the library. Each has still to be compared with the sentence here.

| Here | Atom |
|---|---|
| The row of dominoes | `comb.walks.open-euler`, `comb.graphs.eulerian`, `x.comb.walks.dominoes` |
| Fast, quickly checked | `logic.complexity.machine`, `logic.complexity.np`, `logic.complexity.np-facts` |
| Two wishes | `x.logic.complexity.two-sat` |
| Three wishes for all | `logic.complexity.cook-levin`, `logic.complexity.three-sat`, here by way of the jigsaw |
| To know is to find | `logic.complexity.false-search` |
| The guests hold everything | `logic.complexity.hamilton-cycle` (there a closed walk, here an open one) |
| Sums that think | `logic.complexity.subset-sum` |
| More time | `logic.complexity.hierarchy` |
| Two worlds | `logic.complexity.oracles`. The first book is another one here, written by the length of its texts |

Without an atom, as far as a search shows: the table of groups, the jigsaw that contains every test, few guards, the list with the ticks, cards drawn by chance, shy guests, the round trip a thousand times too long, the closed doors, the shredded word.

## On trust

Still without a proof in the text or in the library:

1. A step on squared paper imitates our usual computers up to a fixed power.
2. Ladner: questions in between, unless everything quickly checked is easy.

Told as news or knowledge from outside, without the mark: The value 4.267 is told as a calculation of physicists.

Reported and not proved: Babai's method. That the method D stays below a constant times 3 to the power n is explained in one sentence and not worked out.

## Checked, and not

`check.mjs` compares the domino law with trying on 3000 small boxes, finds the shredded word in all ways, compares the method for two wishes, the cutting of cards, the search and the method for shy guests with all invitations, multiplies with the tiles, fills frames for a small machine, walks through the streets for small sets of cards, replaces points by three guests, and tests the guards, the sums, the long numbers and the round trips on small cases. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used by a script and brought to its goal. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
