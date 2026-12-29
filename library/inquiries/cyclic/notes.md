# Notes on "One is enough"

Written by Opus 5.6, 28 December 2026. Design: `cyclic`.

## Sources

Opened or searched on 28 December 2026.

| Sentence | Source |
|---|---|
| Maximally even sets, Clough and Douthett 1991 | [Maximal evenness](https://en.wikipedia.org/wiki/Maximal_evenness), opened |
| Toussaint 2005, tresillo | [Euclidean rhythm](https://en.wikipedia.org/wiki/Euclidean_rhythm), opened |
| Babbitt and the theorem on six tones; Patterson 1939 | [Interval vector](https://en.wikipedia.org/wiki/Interval_vector) and [arXiv:2402.00507](https://arxiv.org/abs/2402.00507), **search** |
| Hunting tooth; round slide rules; Artin 1927; | from memory |
| Artin's conjecture announced, October 2026 | [OpenAI's list](https://github.com/openai/math/blob/main/CONTENTS.md), number 029, its summary. Look again before this goes online |
| Costas 1965, Gilbert 1965 and Welch 1982 | [Costas array](https://en.wikipedia.org/wiki/Costas_array), opened, again on 29 December 2026 |
| One for each size up to 31, none known for 32 and 33 | **search**, 28 December 2026: several pages agree, the newest search by others is of 24 November 2026. Look again before this goes online |
| The trick with 31 or 32 cards | an old trick, from memory; our key for the cards is our own |
| Codes of 1023 digits, two registers of ten cells, each thousandth of a second | [GPS signals](https://en.wikipedia.org/wiki/GPS_signals), opened |
| The code of the first satellite differs from its turned copies in 480, 512 or 544 places | calculated on 29 December 2026 from the two registers of the public description (cells 3, 10 and 2, 3, 6, 8, 9, 10, delay 5), and again in `check.mjs`. The first ten digits agree with the published 1440 in octal digits |
| De Bruijn 1946, Flye Sainte-Marie 1894, the number of rings | [De Bruijn sequence](https://en.wikipedia.org/wiki/De_Bruijn_sequence), opened. For words of 3 and 4 digits counted again in `check.mjs` |
| Mirsky and Newman, Erdős, Hough 2015 | [Covering system](https://en.wikipedia.org/wiki/Covering_system), opened |
| Different odd steps: open, and more than 10000 | [arXiv:2607.25628](https://arxiv.org/abs/2607.25628), **search**, not refereed as far as we know |
| Herzog and Schönheim 1974, solvable groups 2026 | [arXiv:2611.11002](https://arxiv.org/abs/2611.11002), **search**, not refereed as far as we know. Look again before this goes online |
| Leaves at about 137.5 degrees; 19 and 31 steps to an octave | from memory |

## Theorems

| Here | Atom or reading | |
|---|---|---|
| Subgroups of a finite cyclic group | `grp.foundations.subgroups-of-cyclic` | linked |
| Every prime has its ring | the reading on units modulo a prime | linked |
| Finite subgroups of a field are cyclic | `grp.abelian.finite-subgroup-of-field-cyclic` | linked, used in try field |
| Multiples of an irrational number | `nt.approx.kronecker` | linked |
| Three gaps | `nt.equidistribution.three-gaps` | linked for the sum, for irrational steps; the text proves both parts, also for fractions |

That there is a finite field with $2^k$ elements is used in try field, "you may use".

## Checked, and not

`check.mjs` tests by numbers: the wheels up to 12; even choices for all sizes up to 40; the ruler for four primes; the arrows for all primes up to 59 and all generators; registers with 2 to 7 cells; the ring of cards; every division of a clock with 4, 6, 8, 9, 10, 12, 16 or 18 hours; the gaps on rings with 97, 360 and 1000 places; the scales up to 60 tones; the four problems. The scales are calculated with rounded numbers and compared to nine decimals.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust.
