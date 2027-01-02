# Notes on "Five equal pieces"

Written by Opus 5.6, 2 January 2027. Design `local`. This is a first draft in the sense of docs/quality: no second session has lifted it yet.

The six readings of this design tell modules near a point, Nakayama's lemma, ranks modulo primes, twisted ideals, generators and idempotent matrices. The text does not repeat them. It takes the question of the design literally and asks single prime numbers, and then the point 0 of a line, what they know.

## Sources

Opened on 2 January 2027.

| Sentence | Source |
|---|---|
| Monsky 1970 | [On dividing a square into triangles](https://doi.org/10.1080/00029890.1970.11992441), title and year from Crossref; the paper was not opened, the proof is written out here |
| Mead 1979 | [Dissection of the hypercube into simplexes](https://doi.org/10.1090/s0002-9939-1979-0537093-6), title and year from Crossref |
| Stein 2000, Krachun 2026 | [arXiv 2611.20240](https://arxiv.org/abs/2611.20240), abstract; a preprint |
| The best cuts into five and seven, the cut into nine | [arXiv 2609.22693](https://arxiv.org/abs/2609.22693), abstract; a preprint |
| Superpolynomial upper bounds, doubly exponential lower bound | [arXiv 1708.02891](https://arxiv.org/abs/1708.02891), abstract |
| The conjecture on harmonic numbers, checked up to 16843 with at most one exception | [arXiv 2503.15714](https://arxiv.org/abs/2503.15714), abstract |

From memory and not looked up again: the years of von Staudt and Clausen (1840), Lindemann (1882), Eisenstein (1852) and of Eswarathasan and Levine (1991).

**This will date:** "Still open", the sentence on Krachun's preprint at the end of "How even is the root of two?", and the sentence on Li's preprint after the problem "The best bad cut".

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Never whole | `nt.padic.harmonic` | there with plus signs and from 1; here any signs, and any stretch |
| The rules for twos | `nt.padic.ultrametric` | not linked; proved in the text for fractions |
| Averages of powers | `nt.padic-analysis.von-staudt` | another statement, proved here; the entry is used for two denominators only |
| An odd number | `top.simplicial.sperner` | there for repeated barycentric subdivisions; here pieces may meet in any way, proved here |
| A size for all numbers | `ring.valuations.chevalley`, `ring.valuations.valuation-ring` | linked, used |
| Monsky, the trapezoid, Eisenstein's theorem | none found | proved here |

**Links to add** once PR 2176 is merged, if its readings on this design fit: none is needed by an argument.

## On trust

Nothing. That pi is transcendental is told as history and serves as an example; the law on the trapezoid is about every transcendental number. The library has the theorem of Lindemann and Weierstrass as `nt.transc.lindemann-weierstrass`. That Li's bound holds for all patterns, and Stein's conjecture, are told as announced and not used.

## Checked, and not

`check.mjs` tests: the areas of the five pieces and their best difference on a net of cuts; the rules for twos and threes; all signed partial sums of the first twelve terms; stretches up to 80; all sixtieths; averages of powers up to 90 and the exponent 14; the denominators of two Bernoulli numbers; all triangles with three colours on four nets; all positions of the two inner corners, and that all can be reached; the coefficients of the five series; Wolstenholme's theorem for the primes below 120. The pieces were used by a script at 1280 and 390 pixels, brought to their goals and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
