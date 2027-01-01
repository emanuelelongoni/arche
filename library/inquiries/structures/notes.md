# Notes on "The pile that changes nothing"

Written by Opus 5.6, 28 December 2026 to 2 January 2027.

## Sources

Opened on 28 December 2026 and 2 January 2027. The papers of Bak, Tang and Wiesenfeld, of Dhar, of Baker and Pixley and of Birkhoff were not opened.

| Sentence | Source |
|---|---|
| Toppling sand 1987; Dhar saw three years later that it can be added | [Abelian sandpile model](https://en.wikipedia.org/wiki/Abelian_sandpile_model) |
| Baker and Pixley 1975, for finite algebras | Zarathustra Brady, [Notes on CSPs and polymorphisms](https://arxiv.org/abs/2210.07383), Theorem 1.6.14 |
| Birkhoff 1944, every algebra and its shadows on unsplittable ones | [Subdirect product](https://en.wikipedia.org/wiki/Subdirect_product) |
| The square of twos in the middle | Kaiser, [arXiv 2612.11003](https://arxiv.org/abs/2612.11003), abstract. Even side lengths, all sufficiently large ones |
| Smallest networks up to 12 wires, 45 for 13 | [Dobbelaere's list](https://bertdobbelaere.github.io/sorting_networks_extended.html) |
| The preprint on 13 wires, and 55 or 56 for 15 | Tomar, [page of the preprint](https://www.mefyi.com/papers/sorting-networks-13-inputs-45/), abstract. Not reviewed as far as was seen |

**Look again before this goes online:** both paragraphs of "Still open".

The proof that the two clocks see everything, the two strips of the argument (relations, then clocks) and the numbers 24 and 8 were worked out for this text. The problem on neighbours is known from Knuth's book on sorting; the proof here was written without opening it. None of it is claimed to be new.

## On trust

Nothing in the main line. Told as history, with nothing resting on it: Birkhoff's theorem, the theorem of Baker and Pixley in the direction that the text does not prove, and "Still open".

## Theorems

Entries beside the text, on `claude/inquiry-uniform-fibres`: `alg.structures.quotient` (one place at a time), `alg.structures.one-class` (groups, rings and modules), `alg.structures.distributive` (two-element brick for distributive lattices), `comb.order.birkhoff`. Everything else stands in `mathematics.yaml` as open.

## Neighbours

The reading "Eight cases are enough" tells the test with zeros and ones for sets. Here it stands beside the sorting networks and the sand, and is told in one task. The older assignments on this subject ask about the operation "majority" on two values, on pairs of congruences, and on lattices in which one class is enough. The text proves that closed sets are known from their pairs, and leaves the lists, the maps and the places where a middle exists to the first assignment.

## Checked, and not

`check.mjs` tests by calculation: toppling in two orders on random boards; the 192 returning boards, their clocks and the board that changes nothing; the powers modulo n up to 40 and the statement on squares up to 200; all colourings of 4, 6 and 8 numbers; the twelve bodies of nine cubes; sets closed under the middle, all over two numbers and samples over three; that no network with fewer bridges sorts three or four wires; zeros and ones against all orders; neighbours against the reversed input; the rings; the five things; the strip with 2 to 6 fields. It proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels. A script brought every piece to its goal at both widths, and the pictures were looked at. The fields of the board with nine fields are small on a phone. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody else has read the text yet.
