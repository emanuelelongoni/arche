# Notes on "Nets on square paper"

Written by Opus 5.6, 2 January 2027. Design `gaussian`. This is a first draft in the sense of docs/quality: no second session has lifted it yet.

The seven readings of this design tell the three kinds of arithmetic modulo p, powers, residues, division in other rings, x² + 2y², angles, and the walk to infinity. The inquiry "On the dots" (`sums-squares`) tells which areas askew squares have. The text does not repeat them. It looks at ideals as patterns that may turn, and asks what such patterns are good for: an average, a way of writing, a tile, a code, the shells of viruses.

## Sources

Opened on 1 and 2 January 2027.

| Sentence | Source |
|---|---|
| The series known in the school of Madhava | [Madhava series](https://en.wikipedia.org/wiki/Madhava_series) |
| Penney 1965 | [A "binary" system for complex numbers](https://doi.org/10.1145/321264.321274), title and year from Crossref; [Complex-base system](https://en.wikipedia.org/wiki/Complex-base_system), which also names Khmelnik 1964 and describes the twindragon |
| Huber 1994, codes for one step | [Codes over Gaussian integers](https://doi.org/10.1109/18.272484), seen through the abstract; it says that the class includes perfect codes that correct one such error |
| Caspar and Klug 1962, T = h² + hk + k² | [Capsid](https://en.wikipedia.org/wiki/Capsid) |
| Shells with T = 7 of both hands | [ViralZone 804](https://viralzone.expasy.org/804), seen through a search extract |
| Landau 1912, Iwaniec | [Landau's problems](https://en.wikipedia.org/wiki/Landau%27s_problems) |
| The circle problem, exponent 209/670 for r², so less than 0.624 for r | [Cen, Gao, Zhang, Zhang, October 2026](https://arxiv.org/abs/2610.21730), abstract; a preprint |

**This will date:** both parts of "Still open", above all the exponent.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Which primes are sums of two squares | `ring.gauss.fermat` | linked, used |
| One factorisation | `ring.quadratic.gaussian-unique` | linked, used |
| Ways to write n as a sum of two squares | `nt.q-series.two-squares` | linked; here the count is proved with factorisation |
| Every pattern is a net | `ring.quadratic.gaussian-principal` | the same theorem, proved here as a picture |
| The series for a quarter of pi | none found in this form | proved here by counting dots |
| Base -1 + i, the island | none found | proved here |
| One factorisation on triangle paper | the reading `dev.ring.quadratic.discs.fill-the-holes` tells it | the text gives the reason for division (distance at most 1/√3) and says the rest follows as before |

**Links to add** once PR 2176 is merged (its readings are not in this branch): in "Nets inside nets" `dev.ring.gauss.worlds.three-tables`, in "A message with a flaw" `dev.ring.gauss.residues.crosses-on-a-board`, in "Shells" `dev.ring.quadratic.discs.fill-the-holes`.

## On trust

Nothing. That a shrunken island has a limit with the area 1 (the twindragon) is told with a link and not used.

## Checked, and not

`check.mjs` tests: nets against votes up to 3,000 on square paper and up to 2,000 on triangle paper; the dots in circles and both bounds of the text; the base on all words with 12 digits and all dots up to 40; the list of 20 words; the blocks of four; the islands up to 9 digits; the table of the code and the messages of the piece; the smallest numbers named. The pieces were used by a script at 1280 and 390 pixels, brought to their goals and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
