# Notes on "Count the ways in"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Abstract" means that only the page with the abstract was read.

| Sentence | Source |
|---|---|
| Lovász 1967 | cited in the abstract of the next one |
| Tests in the plane do not determine a net, and no method decides whether two nets agree on them | Mančinska and Roberson, [Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs](https://arxiv.org/abs/1910.06958), abstract |
| Dvořák 2010 on trees and colours | [On recognizing graphs by numbers of homomorphisms](https://doi.org/10.1002/jgt.20461), Journal of Graph Theory 64, 330–342, bibliographic data only; that it holds this theorem is said in the abstract of [arXiv 2507.14669](https://arxiv.org/abs/2507.14669). The proof in the text is our own |
| Trees see what the rounds of colours see | Dell, Grohe, Rattan, [Lovász Meets Weisfeiler and Leman](https://arxiv.org/abs/1802.08876), abstract |
| The reconstruction conjecture is open | Asilis and others, [Semi-Random Graphs, Robust Asymmetry, and Reconstruction](https://arxiv.org/abs/2509.21516), and [Interval Graphs are Reconstructible](https://arxiv.org/abs/2504.02353), abstracts of 2025. A paper of 2024 in Information Sciences claims a proof and has a corrigendum. No work that accepts it was found |
| Kelly 1957 on trees, the formula with the cards | the article on the conjecture in Wikipedia, with its list of references |
| Babai 2015 | [Graph Isomorphism in Quasipolynomial Time](https://arxiv.org/abs/1512.03547), abstract. A search for work of 2026 found no method with a fixed power that has been accepted |

Look at "Still open" again before the text goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Titles were compared, not every word, and no certificate was looked at.

| Here | Atom | |
|---|---|---|
| Ask the thing itself (Yoneda) | `cat.looks.lemma`, `cat.maps.known-by-maps` and the reading `dev.cat.maps.known-by-maps.ask-the-identity` | the same thought, here said for graphs |
| Trees see what the colours see | `comb.graphs.trees-and-colours`, written with this text on 28 December 2026 | the same; its proof has no certificate yet |
| Maps between nets, nets that are the same | `comb.walks.maps` | same, here loops are allowed where the text says so |

`mathematics.yaml` lists what no atom was found to hold.

Nothing is on trust. The theorem on tests in the plane is told as history, with its source; no argument uses it.

## Checked, and not

`check.mjs` tests by numbers the eleven nets, the sums over groupings (random nets, with loops and without), that nets with at most four points are known by the maps in and by the maps out, products, the squares of nets with at most three points, the five answered questions, the three dictionaries, the worlds up to forty remainders, colours and trees on random nets with five points, and that on all nets with at most five points the trees with at most six points find each difference that the colours find, the two groups with 27 elements, and the problems with cards and clocks. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece and brought it to its goal. Safari, Firefox and a real phone were not tried. The claims in `mathematics.yaml` have Lean certificates by GPT-6.3 Astra (28 December 2026), compared with the claims by Opus 5.6. Nobody has reviewed the text independently.
