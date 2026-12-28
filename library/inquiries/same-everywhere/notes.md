# Notes on "Under any name"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026.

| Sentence | Source |
|---|---|
| 35 gates for 11 wires, 39 for 12, a long calculation checked by a program proved correct | Harder, [An Answer to the Bose-Nelson Sorting Problem for 11 and 12 Channels](https://arxiv.org/abs/2012.04400), abstract. |
| 45 gates for 13 wires suffice, 51 for 14 | [Dobbelaere's table](https://bertdobbelaere.github.io/sorting_networks.html), read 28 December 2026; it lists 43 to 45 for 13 wires and 47 to 51 for 14. Juillé 1995 from the manuscript below |
| Fewer than 45 do not suffice for 13 | Tomar, [Sorting networks on 13 inputs need 45 comparators](https://www.mefyi.com/papers/sorting-networks-13-inputs-45/), 25 November 2026: abstract, introduction and what its Lean proof assumes were read. A manuscript without review; we did not run the Lean proof. A [version of 27 December](https://www.alphaxiv.org/abs/2612.sorting-networks-comparator-lower-bounds) gives 50 or 51 for 14 wires. **Look again before a release** |
| Borchardt 1860, Cayley 1889, Joyal's proof | the article on Cayley's formula in Wikipedia, with its references |
| No leader in a ring of equal computers | the article on leader election in Wikipedia; the proof is in the text |
| A language for quick programs that cannot see names, Gurevich's conjecture | Blass, Gurevich, Shelah, [Choiceless Polynomial Time](https://arxiv.org/abs/math/9705225), abstract ("one of us conjectured the negative answer"). That the language of that paper is not enough is claimed in a [preprint of September 2026](https://github.com/openai/math/blob/main/lean/docs/243.md) with a formal version; this does not settle the conjecture, and the text does not mention it |

From memory, without a source that was opened: that Angluin wrote this in 1980, and that a proof of Gurevich's conjecture would separate P from NP (by Fagin's theorem NP has such a language). Look at these and at "Still open" again before the text goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Titles were compared, not every word, and no certificate was looked at. The law on blind rules is Yoneda's lemma for the functor $X \mapsto X^n$ on sets (`cat.looks.lemma`, reading `dev.cat.maps.known-by-maps.ask-the-identity`). Trees by determinants stand in the inquiry `determinant`; here they are counted by Joyal's proof. The natural rules on groups and "four from two" stand in `dev.cat.natural.power-maps.a-rule-for-everyone` and in `choice` and are left out here.

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers that no network with at most four gates sorts four numbers, the rule of zeros and ones on random networks, the four boxes on all lists with at most four letters, the four middles, the seventh, the centres of the figure with four corners, which mean fits which change, the orders and rearrangements of three, Joyal's matching in both directions for all maps up to five points, the peeling of random trees, the race, sorted tables and coloured rings up to eight computers. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece and brought it to its goal. Safari, Firefox and a real phone were not tried. The claims in `mathematics.yaml` have Lean certificates by GPT-6.3 Astra (28 December 2026), compared with the claims by Opus 5.6. Nobody has reviewed the text independently.
