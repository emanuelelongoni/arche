# Notes on "Between round mirrors"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source |
|---|---|
| Thomson's letter to George Boole of 2 September 1845, "The leading principle is that of what may be called images" | [Extracts from the Boole-Thomson correspondence](https://mathshistory.st-andrews.ac.uk/Extras/Boole_Thomson_correspondence/), read there. The kaleidoscope stands in the same letter |
| He was twenty-one | born on 26 June 1824: general knowledge, and a search result that calls him 21 in 1845 |
| The dimension 1.3056867..., 128 decimals with proof, no formula known | P. Vytnova, C. Wormell, [arXiv 2406.04922](https://arxiv.org/abs/2406.04922), abstract page. The digits: Thomas and Dhar 1994 (1.305686729) and McMullen 1998 (1.305688), as quoted in a summary of that paper: search |
| The number of circles with curvature at most $T$ grows like a constant times $T^\delta$ | A. Kontorovich, H. Oh, [arXiv 0811.2236](https://arxiv.org/abs/0811.2236), J. Amer. Math. Soc. 24 (2011): search |
| Zaremba 1971; bounded partial quotients for almost all denominators | J. Bourgain, A. Kontorovich, [arXiv 1107.3776](https://arxiv.org/abs/1107.3776), abstract |
| The bound 5 was Zaremba's suggestion | [a table of constants kept by T. Tao and others](https://teorth.github.io/optimizationproblems/constants/58a.html), read there |
| One fixed bound for prime (and square-free) denominators; for general large $q$ under mild conditions $O(\sqrt{\log q})$ | I. Shkredov, [arXiv 2603.14116](https://arxiv.org/abs/2603.14116), version 2 of June 2026, Corollary 1, read by the reviewer |
| His method gives all denominators with results of Tang and Zhang | [abstract of his talk in Stanford, 3 June 2026](https://mathematics.stanford.edu/events/some-results-korobov-and-larcher-and-zarembas-conjecture), read there |
| One bound for all denominators | X. Zhang, [arXiv 2605.02518](https://arxiv.org/abs/2605.02518), abstract page, version 2 of May 2026, not withdrawn on 30 December 2026. No independent confirmation was found |

**Look again before this goes online:** everything under "Still open", above all Zhang's proof.

## On trust

Nothing in the main line. Told, and no argument leans on it: the dimension and the counting law for touching coins, everything under "Still open".

From physics the text takes the potential $\frac qd$ and that it is constant in metal. That only one harmonic function has the given values is linked for balls that stand apart. For touching balls the text states only what the charges do.

## Theorems

| Claim | Atom |
|---|---|
| A reflection in a circle keeps circles and lines, and angles | `geo.inversion.circles` |
| Two circles without a common point can be made concentric | `geo.inversion.coaxal` |
| Only one potential with given values | `ana.potential.maximum`, used for the difference and its negative |
| Neighbours in a Farey sequence | `geo.lattice.farey` |
| The golden ratio is hardest to reach | `nt.continued-fractions.hurwitz` |
| Lengths and areas in the half plane | `geo.hyperbolic.half-plane`, `geo.hyperbolic.area` |
| As many infinite words as real numbers | `set.size.continuum` |
| Dimension of self-similar sets, named only as a relative | `ana.fractals.self-similar` |
| The strong law of large numbers | `prob.martingales.strong-law` |

Everything else that the text states and proves is in `mathematics.yaml`, without a certificate.

## Neighbours

The eleven readings of `circles` ask what one inversion keeps, and count closed chains of coins. Repeated reflections stand there only in the four steps of a ring of beads and in the exchange of one coin in a packing. The readings on continued fractions build the digits from Euclid's algorithm and from good fractions. Here they are the runs in a word of mirrors.

## Checked, and not

`check.mjs` tests by numbers: the count of raisins for all angles with $q \le 30$, the reflection in a reflected circle, the crowd points and speeds, all charges and potentials, ways home and heights, the mediants and addresses, sizes and places of the discs, the probabilities (by 40 000 games), the counts of coins and the denominators up to 5000. Not tested by a computer: the proofs.
