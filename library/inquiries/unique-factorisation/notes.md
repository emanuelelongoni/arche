# Notes on "The missing three"

Written by Opus 5.6, 28 December 2026. Design `unique-factorisation`.

The readings of this design prove unique factorisation from Euclid's lemma, from subtraction and from principal ideals, and they show ideals as missing divisors. The text does not repeat them. It asks what is missing when there are several ways to factor, in six places where the answer looks different: a world of numbers with a step, sets of numbers, messages without gaps, a grid in the plane, an argument about a square and a cube, and a row of primes.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| Networks that hang together split in one way, those of several pieces need not | [Cartesian product of graphs](https://en.wikipedia.org/wiki/Cartesian_product_of_graphs), which refers to Imrich and Klavžar, 2000 |
| SOS is keyed without gaps; the signs of the letters | [Morse code](https://en.wikipedia.org/wiki/Morse_code) |
| Kummer in the 1840s, ideal numbers | [Ideal number](https://en.wikipedia.org/wiki/Ideal_number): 1844, 1846, 1847 |
| Euler 1772, forty primes | [Formula for primes](https://en.wikipedia.org/wiki/Formula_for_primes) |
| Heegner 1952, Baker 1966, Stark 1967 | [Stark–Heegner theorem](https://en.wikipedia.org/wiki/Stark%E2%80%93Heegner_theorem), [Class number problem](https://en.wikipedia.org/wiki/Class_number_problem) |
| Heegner a private scholar from Berlin, died in 1965 | [Kurt Heegner](https://en.wikipedia.org/wiki/Kurt_Heegner) |
| Infinitely many worlds with unique factorisation: not proved, Gauss's conjecture | [List of number fields with class number one](https://en.wikipedia.org/wiki/List_of_number_fields_with_class_number_one), [Class number problem](https://en.wikipedia.org/wiki/Class_number_problem) |

**This will date:** "Still open". Searched on 28 December 2026: nothing newer found.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| The number of factors is fixed for at most two kinds | `ring.factors.carlitz` | that is for ideals; the case of a step is proved here |
| Primes of every kind | `nt.analytic.dirichlet` | linked and used |
| Two shapes, primes and the last digit | `nt.ideals.five` | linked; the shapes are proved here directly |
| A square, 26, a cube | `nt.diophantine.square-plus` | the proof is told, with `nt.diophantine.factor` for uniqueness |
| The world with the halves for 19 | `nt.ideals.not-euclidean` | linked and used |
| Primes in a row | `nt.ideals.rabinowitsch` | proved here in another way, for every q and without classes, also where the world is not the largest one |
| Principal ideals give unique factorisation | reading `dev.ring.factors.pid-unique.two-halves` | linked and used |
| Splitting a row | none that we found | proved here |
| The missing splinter | none that we found | proved here |
| Short words | `prob.codes.mcmillan` | linked and used in one task |

## On trust

Nothing. That there is no q beyond 41 is told as history with who, when and source. No argument leans on it. A proof stands in an open pull request (3002). Once it is merged and has a certificate, the sentence "So 41 is the last number of its kind" can link it, and so can the number nine in "Still open".

## Checked, and not

`check.mjs` tests: the numbers that cannot be split up to 2000, all worlds with a step up to 12, all splittings of rows up to 36 by a search, the law on splinters for all lists of at most three words with at most three signs on messages of at most seven signs, lengths up to 4000 for three steps, the two shapes of the six collections in the piece, primes up to 3000 as sums, the argument and the search for 50 values of k, rows for q up to 400. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
