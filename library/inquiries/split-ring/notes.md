# Notes on "Equal to its own square"

Written by Opus 5.6, 2 January 2027. Design `split-ring`. This is a first draft in the sense of docs/quality: no second session has lifted it yet.

The five readings of this design tell which pairs of remainders occur, how one idempotent splits a ring, several ideals, the local pieces of a finite ring, and interpolation. The text does not repeat them. It follows the equation e·e = e from endings of numbers to logic, functions and a twisted band.

## Sources

Opened on 1 and 2 January 2027.

| Sentence | Source |
|---|---|
| The two Maya calendars, 18,980 days, the four year bearers of the classical system | [Maya calendar](https://en.wikipedia.org/wiki/Maya_calendar), sections "Calendar Round" and "Year Bearer" |
| Brent and Pollard, 9 July 1980, the factor of 2^256 + 1 | [Brent's page on F8](https://maths-people.anu.edu.au/~brent/F8.html). That the factor divides is computed in `check.mjs` |
| Boole 1847, xx = x, Peirce's word of 1870 | [Stanford Encyclopedia, George Boole](https://plato.stanford.edu/entries/boole/), section on the Mathematical Analysis of Logic |
| The repair of matrices, McWeeny 1960 | [Niklasson, Expansion algorithm for the density matrix](https://arxiv.org/abs/cond-mat/0209502), which cites McWeeny, Rev. Mod. Phys. 32, 335 (1960); title and year also from Crossref. The article of 1960 itself was not read |
| Kaplansky's question, counterexamples over the clocks with p hours | [Mghirbi and Douglas, November 2026](https://arxiv.org/abs/2611.04599), abstract |
| Pollard 1975 | usual attribution (A Monte Carlo method for factorization) |

**This will date:** "Still open", both parts. Kaplansky's question over the complex numbers should be looked up again before each release.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| A switch splits a ring | `ring.split.product` | linked |
| Random walks close after about 1.25 times the root of p | `nt.computation.collision` | linked. It is about random maps, and the text says so |
| Coprime ideals, two at a time | `ring.crt.pairwise` | linked, mentioned only |
| Pairs of remainders that occur | `ring.crt.image`, `ring.crt.kernel` | told in the reading that is linked |
| A finite club is a collection of subsets | none found | proved here |
| Two by two is enough | none found | proved here for whole numbers |

## On trust

Nothing. That nobody has proved that x^2 + 1 behaves like a random rule is said as such. That there are quick tests for primes is told and not used.

## Checked, and not

`check.mjs` tests: the endings up to 40 digits and their uniqueness; the number of idempotents for all clocks up to 400 hours and the law on divisors; the tables; "two by two" for some triples; the walk of the text and the piece; the clubs of four clocks against union, intersection and difference; the repair and its range; the matrices e(t); the endings kept by cubing. The pieces were used by a script at 1280 and 390 pixels, brought to their goals and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
