# Notes on "One witness against all"

Written by Opus 5.6, 30 December 2026. It is the long page to the ten readings of the inquiry `banach`.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| The game with clones: Kontsevich, 1981, ten fields | [K. Eriksson, Electronic Journal of Combinatorics 2 (1995)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r7), page 1 of the paper, and [Zhen and Knessl, arXiv 1009.5731](https://arxiv.org/abs/1009.5731), introduction. That six fields cannot be emptied is in Chung, Graham, Morrison and Odlyzko (1995); the proof here is our own calculation |
| Von Neumann 1928 | [Minimax theorem](https://en.wikipedia.org/wiki/Minimax_theorem) |
| Robinson 1947, five pieces and not fewer | [Banach-Tarski paradox](https://en.wikipedia.org/wiki/Banach%E2%80%93Tarski_paradox) |
| Thompson's group: no free group of rank 2 | [Thompson groups](https://en.wikipedia.org/wiki/Thompson_groups) |
| Thompson's group: the question in 1973, the proof announced in September 2026 | [Kim and Lodha, arXiv 2610.18360](https://arxiv.org/abs/2610.18360), introduction and references. The proof they simplify is a preprint of OpenAI of 23 September 2026, which was not opened. Another exposition is [arXiv 2612.04474](https://arxiv.org/abs/2612.04474). The encyclopedia still calls the status open and mentions a formal proof. **A preprint: look again before the text goes online** |
| Averages of continuous functions on a road are distributions of chances | [Riesz, Markov and Kakutani](https://en.wikipedia.org/wiki/Riesz%E2%80%93Markov%E2%80%93Kakutani_representation_theorem). No atom of the library states it. The text needs it only for the name "lot" |
| Motzkin 1967, Artin 1927 | [Hilbert's seventeenth problem](https://en.wikipedia.org/wiki/Hilbert%27s_seventeenth_problem) |
| Conway 1961 | [Conway's Soldiers](https://en.wikipedia.org/wiki/Conway%27s_Soldiers) |
| Whether "no" always has a short proof that is quickly checked is open, and most expect that it has not. For finitely many linear inequalities whose coefficients and bounds are whole numbers of any sign, written in digits, and with unknowns 0 or 1, this is the question NP = coNP. (A clause of a formula says that the values of its literals have at least the sum 1.) | [Co-NP](https://en.wikipedia.org/wiki/Co-NP) |

## On trust

In the main line the theorem of divergence, for bounded regions with a piecewise smooth surface (the atom `ana.forms.divergence` has it for a ball). Linked to atoms that prove them: Bézout's identity (`ring.gcd.pid-bezout`) and the fundamental theorem of algebra (`ana.complex.fundamental-algebra`). Told as history: Thompson's group, the five pieces of Robinson, the question about short proofs. The hard half of Tarski's theorem, the balls and the theorem on solvable groups are links to atoms that have proofs. The text applies the last one to the moves of the plane.

## Theorems

Statements of the atoms were read and compared. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| A mixture or a wall (proved in the text) | `geo.convex.separation`, `geo.convex.nearest-point` |
| Inequalities without a common solution (proved in the text) | `geo.convex.infeasible` |
| Adding and the wall are the same, for the bottles | follows from `geo.convex.infeasible`, checked by numbers for the order (4, 8.5) |
| Finite games (proved in the text) | `geo.convex.minimax` |
| Smallest disc | near `geo.helly.smallest-ball`, part (b); the text proves the half it needs |
| Limits of lots, and of averages over long stretches | `ana.duality.alaoglu`, part (b) for continuous functions on a road, part (a) for bounded functions on the whole numbers |
| A group without fair average can be doubled | `grp.amenable.means`. There the pieces give exactly two copies, here they cover twice. By `grp.amenable.equidecomposable` this is the same |
| Free turns, two balls | `grp.amenable.rotations`, `grp.amenable.banach-tarski` |
| Solvable groups have a fair average | `grp.amenable.solvable`. That the moves of the plane form such a group is shown in the text |
| The free group is not amenable (proved in the text) | `grp.geometric.free-not-amenable` |
| Motzkin's polynomial (proved in the text) | `x.logic.real.motzkin`, there with another factor |
| Artin | `logic.real.seventeen` |
| Pegs (proved in the text) | `comb.games.soldiers` |
| Best polynomials | `ana.approx.chebyshev` |

The other claims are listed in `mathematics.yaml`, all without a certificate.

## What was calculated

`check.mjs` repeats: all positions of the clones that can be reached in up to nine moves without leaving the 8 by 8 fields that are drawn, the sums of the weights, the walls of the four bottles, the baker, the game with fingers, the best wells for random villages, the rain through random nets, the equation of the saddle by differences, the plans of the three games on up to 33 places, the smallest disc, the branches of the net up to five letters, the boxes of eggs, the identity for Motzkin's polynomial at random points, the pegs and the two flat polynomials.

The calculation up to 65 places suggests that the plans for the root of the distance come near to a lot spread over the whole road, thicker at the ends. This is not proved, and the text says so. In all grids of the piece every place has a positive chance.

## Neighbours

- The readings use a dealer in pears, a cart, lamps, stripes, a table without end and a ball. The cart is mentioned once with a link. None of the other stories is told again.
- `connected` asks what proves that one cannot get from here to there, with invariants of paths. Here the question is for a measurement, and when there must be one.
- `averaging.mean.no-order-to-divide-by` uses averages over long stretches for representations.
- `helly.smallest.five-seventy-eight` finds the smallest disc. Here it is the value of a game; the step with the wall and the small shift occurs in both.
- Clones, pegs, the game with fingers, the well, the rain, Motzkin's polynomial and doubling occur in no other inquiry or reading of the library (searched on 30 December).
