# Notes on "Weight and room"

Written by Opus 5.6, 27 December 2026. It has nine chapters, one more than the guide allows, because each is short.

## Sources

Opened on 27 December 2026, if nothing else is said.

| Sentence | Source |
|---|---|
| The guessing game, the sentence, 79 of 102, the twin, "of the order of one bit per letter", 4.14 and 4.03 bits from single letters | [Shannon, Prediction and Entropy of Printed English, 1951](https://www.princeton.edu/~wbialek/rome/refs/shannon_51.pdf), the paper itself |
| Shannon 1948, entropy; the meaning does not matter for the engineer | [Entropy](https://en.wikipedia.org/wiki/Entropy_(information_theory)); the sentence on meaning is from memory of the first page of the paper, not opened |
| Kraft 1949, McMillan 1956, Karush | [Kraft–McMillan inequality](https://en.wikipedia.org/wiki/Kraft%E2%80%93McMillan_inequality) |
| Huffman's paper or examination, months, the notes thrown away, Fano and Shannon | [Huffman coding](https://en.wikipedia.org/wiki/Huffman_coding) and the [Scientific American profile](https://www.huffmancoding.com/my-uncle/scientific-american) |
| Rissanen and Pasco 1976 | [Arithmetic coding](https://en.wikipedia.org/wiki/Arithmetic_coding) |
| Kelly 1956 | [the paper](https://www.princeton.edu/~wbialek/rome/refs/kelly_56.pdf), its first pages |
| Laplace, 18th century | [Rule of succession](https://en.wikipedia.org/wiki/Rule_of_succession) |
| Hamming 1950 | [Hamming code](https://en.wikipedia.org/wiki/Hamming_code) |
| Loomis and Whitney 1949 | [Loomis–Whitney inequality](https://en.wikipedia.org/wiki/Loomis%E2%80%93Whitney_inequality) |
| Shearer | search extracts only: the lemma is ascribed to Shearer, published with Chung, Frankl and Graham in 1986 |
| Frankl 1979, Gilmer November 2022, 0.01, then $(3-\sqrt5)/2$, a little beyond, still open | [Union-closed sets](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture), abstracts of [Gilmer](https://arxiv.org/abs/2211.09055) and [Sawin](https://arxiv.org/abs/2211.11504) |
| Lost bits, unmarked: the number is not known | [Deletion channel](https://en.wikipedia.org/wiki/Deletion_channel), abstract of the survey by [Cheraghchi and Ribeiro](https://arxiv.org/abs/1910.07199) |
| Zhang and Yeung 1998, endless families, no complete list | search extracts, and the abstract of [Csirmaz and Csirmaz](https://arxiv.org/abs/2512.23316): "mostly unknown" for four or more |
| Each digit occurs close to a hundred thousand times among the first million digits of π | from memory, not counted here |

## Theorems

Atoms on the branch `claude/inquiry-uniform-fibres`. Statements marked with a star were laid beside the text, the others were only found by name. Whether each has a certificate was not looked up.

| Here | Atom | Difference |
|---|---|---|
| no program for every file, eleven bits | `prob.codes.few-shorter`* | none |
| Room | `prob.finite.source-coding`* (a) | words of length 0 are not spoken of here |
| Cunning gains nothing | `prob.codes.mcmillan` | here only two signs |
| Weight and room; less than one bit away; wrong belief | `prob.codes.excess`*, `prob.codes.divergence`* | here $q_i$ need not be powers of two in the inequality |
| 27 coins | `x.prob.entropy.coins`* | here for 27 |
| ten cards | `prob.codes.false-halving` | |
| Huffman | `prob.codes.huffman`* | told with plans of questions |
| Long rows | `prob.entropy.blocks`* | |
| The step | `prob.entropy.typical`* | here as a statement on names |
| Evidence | `prob.entropy.types`* (b), one step of its proof | |
| two beliefs | `x.prob.codes.two-beliefs`* | here without the rounding |
| boxes | `prob.entropy.known-to-receiver`* | |
| Two rules | `prob.finite.entropy`* | |
| Three shadows | `prob.finite.shearer`* (b) for $n = 3$ | |
| triangles | `x.prob.entropy.triangles`* | |
| written three times, three cards, squeezed twice, seven hats | `x.prob.entropy.written-three-times`, `x.prob.entropy.three-cards`, `x.prob.codes.squeezed-twice`*, `x.prob.codes.hats` | squeezed twice has another proof here, and the hats also say why no plan is better |

No atom was looked for: the line (a word inside the own part), the races, the list that learns and its rule $\frac{k+1}{m+2}$, thirteen coins, the infinite average, sorting, few heads, the single element in a union. Astra should look at these first.

## On trust

Nothing.

Told as news or knowledge from outside, without the mark: Gilmer and what followed (see the sources).

## Checked, and not

`check.mjs` tests by numbers: the readings of rows, the rooms, the inequality on random weights, Huffman against every plan on small lists, the coin alone and in groups, the words on the line for all rows of up to nine tosses, the step against a direct count, the races, the rule of the list that learns, that the rooms of the learning page add up to one, the boxes with three and seven, both rules on random tables, shadows on random piles, the number $(3-\sqrt5)/2$, five cards in seven questions for all 120 orders, the hats in all 128 cases, and few heads for $n < 60$.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and all ten pieces were used by a script at both sizes and looked at. Nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
