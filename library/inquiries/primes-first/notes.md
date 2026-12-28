# Notes on "Paid in primes"

Written by Opus 5.6, 27 December 2026. Design `primes-first`.

One idea carries the text: the logarithm of $n!$ is a bill that the primes have to pay. The bound for the number of primes from an integral is left to `nothing-between`, and Euler's product, the zeta function and the four last digits to the treatise on the primes.

## Sources

Opened on 27 December 2026. The papers of Chebyshev, Mertens, Turán and Erdős themselves were not opened.

| Sentence | Source |
|---|---|
| Bertrand 1845, Chebyshev 1852; the question about squares is open | [Bertrand's postulate](https://en.wikipedia.org/wiki/Bertrand%27s_postulate) |
| Mertens 1874, with the constant 2 | [Mertens' theorems](https://en.wikipedia.org/wiki/Mertens%27_theorems) |
| Chebyshev, 1848: if there is a limit, it is 1; Hadamard and de la Vallée Poussin, 1896, independently | [Prime number theorem](https://en.wikipedia.org/wiki/Prime_number_theorem) |
| Hardy and Ramanujan; Turán 1934 | [Hardy–Ramanujan theorem](https://en.wikipedia.org/wiki/Hardy%E2%80%93Ramanujan_theorem) |
| Erdős 1955, the multiplication table; the rate with the exponent 0.086 | [Ford, Integers with a divisor in (y, 2y]](https://arxiv.org/abs/math/0607473) (the paper itself) |
| Numbers and shuffles are studied side by side | [Ford, lecture notes](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf) (the first pages) |
| Zhang 2013, the bound 246 | [Prime gap](https://en.wikipedia.org/wiki/Prime_gap) |
| Smaller numbers in 2026 | the same page, and [Stadlmann's preprint](https://arxiv.org/abs/2608.31126) with 240 (abstract) |
| Two proofs of the Riemann hypothesis announced | [Banks](https://arxiv.org/abs/2612.09198), an account of the proof by Alpöge and Claude; [Hassanat](https://arxiv.org/abs/2612.08225), on the review that has begun; [the second proof](https://github.com/openai/math/blob/main/lean/docs/384.md), scope of the formal version, with a [report on two independent runs](https://onthewire.ai/article/openai-says-it-has-proved-the-extended-riemann-hypothesis-and-two-independent-ru). Abstracts, scope and report read, on 28 December 2026. **This will date** |

**This will date:** the sentence on neighbours. Bounds of 240 and less were announced from August 2026 on and were not peer-reviewed. The text says "announced". Look again before it goes online.

Without a source: Euclid's proof, the sentence on the Riemann hypothesis (well known, and told in the treatise on the primes), and the share of about a fifth in a table with a million rows. The last one is our own estimate from 20,000 random fields, $0.2005$. The same program gave $0.2250$ for ten thousand rows, where the exact share is $0.22504$.

## Theorems and atoms

Read beside the atom's statement on `claude/inquiry-uniform-fibres`, not beside its certificate.

| Here | Atom | Difference |
|---|---|---|
| $N\le2^k\sqrt N$ | `nt.primes.bounds` (c) | none |
| Powers of $p$ in $n!$ | `nt.primes.legendre` | title only compared |
| The bill must be paid | no atom | one half of the next one, with $p-1$ |
| The account of the primes | `nt.functions.mertens-first` | there the constant 4, here 3 |
| The middle number, the stripes | `nt.primes.central-binomial`, `nt.spread.stripes` | the same bounds; of the second the title only |
| $T(n)<3n$ | `nt.primes.chebyshev-upper` | weaker here: the atom has the product at most $4^n$ |
| How many primes there are | `nt.functions.chebyshev-order` | there $\frac16$ and $5$, here $\frac13$ and $7$ |
| The law without rounding | `nt.functions.irreducible-count` | there any finite field; here the field with two elements, in the dress of binary numbers |
| Division and one factorisation without carrying | no atom compared | polynomials over a field |
| A limit can only be 1 | `nt.spread.only-limit` | none; the step from $T$ to $\pi$ is only sketched here |
| Cycles of length $k$ | `grp.permutations.average-number-of-cycles` | none |
| The reciprocals of the primes | `nt.analytic.mertens` (a), `nt.primes.reciprocals` | there with a constant $M$; here only the difference of two places, with an explicit error |
| The share $\ln 2$ | `nt.elementary-primes.smooth` | special case $u=2$ |
| The typical number | `nt.elementary-primes.hardy-ramanujan` | there with $\ln\ln x$ and every $\varepsilon$, here with $A$ and $\frac14$ |
| The table is nearly empty | `x.nt.elementary-primes.multiplication-table` | none |
| Numbers in a row without a prime | `nt.spread.gap` | none |
| A prime between $n$ and $404n$ | `nt.primes.bertrand` | much weaker here, but proved; the atom's statement is quoted |
| Bricks among the even numbers | no atom found | |
| Prime pairs | `nt.spread.pairs` | none |
| Never whole; $n!$ no square | `nt.padic.harmonic`, `x.nt.primes.factorial-square` | the second asks for more |
| Rings of beads | `fld.power.necklaces` | there $q$ colours and also the total of all necklaces; that the counts for each $d$ agree is the same |
| Rich and poor | `nt.functions.divisor-average` | the same average; the typical number of divisors has no atom that we found |

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `nt.primes.bertrand`.

Quoted besides: the prime number theorem, Ford's rate, and what stands under "Still open".

## Checked, and not

`check.mjs` tests the numbers in the text, both accounts and the bounds for $\pi$ and $T$ at every whole number up to a million, the stripes up to $n=500$, the law without rounding up to length 12, all shuffles of seven cards, the prime pairs up to 400, and what the pieces say. The numbers for a hundred million and for the table with ten thousand rows were counted once by a separate program that is not kept here. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded and looked at, and the pieces were used by a script at both sizes. The writer read the text once more from the first line to the last. Nobody has reviewed the mathematics independently, and no Lean certificate was written for it. Safari, Firefox and a real phone were not tried.
