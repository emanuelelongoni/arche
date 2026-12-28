# Notes on "A seam in the number"

Written by Opus 5.6, 28 December 2026. Design `polynomials`.

The readings of this design show the tools with which one decides about one polynomial: Gauss's lemma, values, remainders, slopes, the resultant, counting factors modulo a prime. The text does not repeat them. It asks where the polynomials that come apart are: in numbers that have a seam, at special values of a letter, on lines among all quadratics, in the outline, in a determinant, in a family of curves.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| Landry 1869, Aurifeuille two years later | [Aurifeuillean factorization](https://en.wikipedia.org/wiki/Aurifeuillean_factorization) |
| Euler 1732, five known primes of Fermat | [Fermat number](https://en.wikipedia.org/wiki/Fermat_number) |
| Coefficients 0 and 1, under a generalised Riemann hypothesis | [Breuillard and Varjú, arXiv 1810.13360](https://arxiv.org/abs/1810.13360) |
| Without the hypothesis | [Kogler, arXiv 2609.26771](https://arxiv.org/abs/2609.26771), version of 14 October 2026, a manuscript |
| Ferrari 1540, printed by Cardano 1545 | [Quartic function](https://en.wikipedia.org/wiki/Quartic_function) |
| Outlines, Ostrowski, the hard puzzle | [Gao and Lauder, arXiv math/0012099](https://arxiv.org/abs/math/0012099), seen through its abstract and through papers that cite it |
| Factoring modulo a prime without chance | [the catalogue of manuscripts at github.com/openai/math](https://github.com/openai/math), number 142 |

**This will date:** the two manuscripts of autumn 2026, and "Still open". Has anybody examined them?

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Powers of two as exponents | `ring.roots.cyclotomic-prime-power` | linked |
| The pieces of a power minus one | `fld.galois.cyclotomic` | linked |
| A fourth power plus a number | `ring.factoring.quartic` | linked and used in one task |
| Accidents are rare | `fld.parameter.hilbert` | linked; only the first step is shown |
| A square after a cube | `nt.diophantine.eight-nine` | linked |
| Most of them hold | `nt.functions.irreducible-count` | the count on one clock is linked, the law is proved here |
| Tables moved round, powers, mirrored with a minus | `ana.finfourier.circulant`, `lin.exterior.vandermonde`, `comb.matchings.pfaffian` | linked; the smallest cases are proved here |
| Two lines | `lin.forms.diagonal`, `fld.inverse-galois.resolvent` | one direction is proved here, the other uses the linked entry; the resolvent there is the same cubic, up to the choice of the letter |
| Outlines are added; the determinant holds together | none that we found | proved here |

## On trust

Nothing. The results on random polynomials with coefficients 0 and 1 are told with who, when and source, and no argument leans on them. One sentence rests on the inequality that at least one polynomial in 2n does not come apart modulo a prime. It follows from the linked count, and `check.mjs` tests it for small cases.

## Checked, and not

`check.mjs` tests: all factors of the piece as polynomials and as numbers, the coefficients of the first 105 pieces, the three primes of Landry's number, the fields of the three seams, the four families by a search for factors, the bound for quadratics up to 400, the number 331 by a search for all factors of degree at most five with coefficients up to 4, the ways to divide the arrows, 300 products of polynomials in five directions, 1000 tables. The number 331 was also found by a computer algebra system. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
