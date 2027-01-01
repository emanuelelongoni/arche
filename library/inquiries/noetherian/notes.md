# Notes on "Still on the curve"

Written by Opus 5.6, 29 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3552. No certificate has been written for the claims in `mathematics.yaml`.

## What it adds

The eight readings `dev.ring.noether.*` each answer one question about rings in which ideals cannot climb for ever. This page follows one question that a reader can see: how often must one look until one knows that a moving point stays on a curve for ever? It leads from the zeros of a polynomial to Dickson's lemma, to Hilbert's theorem over a field, and to what follows from the ending alone. New beside the readings are the law of standstill with its use for programs, the proof of Hilbert's theorem from the largest terms (the reading `hilbert.the-lowest-first` goes through the lowest degree), the length of the longest game with a limit, a bound for the looks from it, the way backwards from an accident, reversible rules on closed sets, and the times at which a point comes to a plane.

The nearest long pages are in pull request 2177. `finite-memory` tells Higman's lemma and why each set of words has finitely many smallest ones; here words appear once as a contrast, with a link. `one-argument` tells of a game that ends without a bound, by ordinals; here the bound itself is calculated, and no ordinals are used. `diophantine` asks when one may stop searching for solutions. The reading `dev.ring.noether.words.two-codes` has the other well known use of the theorem and is linked.

## Sources

Seen on 29 December 2026 in search results or abstracts, unless something else is said.

| Sentence | Source |
|---|---|
| Gordan's words, first reported 25 years later, after his death | [Paul Gordan](https://en.wikipedia.org/wiki/Paul_Gordan), which follows Colin McLarty and names Max Noether's obituary, Mathematische Annalen 75 (1914) |
| Growth of the longest games, as fast as Ackermann's function | Figueira, Figueira, Schmitz, Schnoebelen, [Ackermannian and primitive-recursive bounds with Dickson's lemma](https://arxiv.org/abs/1007.2989) |
| The rational quartic is cut out by two surfaces in characteristic $p$; open in characteristic $0$ | [Quasi-cyclic modules and coregular sequences](https://arxiv.org/pdf/1907.05472); that the proof is Hartshorne's, of 1979: [Mathematica Slovaca 37 (1987)](https://dml.cz/bitstream/handle/10338.dmlcz/129469/MathSlov_37-1987-3_9.pdf). His own paper was not seen |
| Gordan for two unknowns, Hilbert for any number | [Gordan](https://mathshistory.st-andrews.ac.uk/DSB/Gordan.pdf), Dictionary of Scientific Biography |
| Reaching a mixture exactly: Mayr 1981; growth like Ackermann's function, 2021 | [arXiv 2105.08551](https://arxiv.org/abs/2105.08551), [arXiv 2104.12695](https://arxiv.org/pdf/2104.12695) |
| Skolem's problem: four coordinates | [Completing the picture for the Skolem problem on order-4 sequences](https://arxiv.org/html/2409.01221) |
| Skolem's problem: announcements of December 2026 | [MathWorld](https://mathworld.wolfram.com/SkolemProblem.html), opened: several claims, one of them with a check of its formal proof by a second person, others conditional or not checked |

**Look again before this goes online:** the state of Skolem's problem.

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| No infinite game; finitely many corners | `ring.groebner.dickson`, `logic.termination.well-quasi-order` | proved in the text |
| Hilbert's theorem | `ring.groebner.division`, `ring.groebner.basis` | proved in the text over a field, for the order by degree; the atoms allow any monomial order |
| Fast growth | `logic.diagonal.ackermann` | the text only says that the growth is as fast, and links the function |
| Closed sets cannot go down; finitely many pieces | `geo.varieties.correspondence` | the atom needs an algebraically closed field; the text proves what it says for real points |
| Words with gaps | `logic.termination.higman`, `logic.automata.higman` | quoted by a link |
| Times of a linear rule with rational numbers | `nt.padic-analysis.skolem` | quoted by a link; the atom is about linear recurrences whose last coefficient is not $0$, and the text says why the values satisfy one from some time on |

| A substitution that hits everything | `ring.climb.surjective` | the atom is about modules; the text proves the statement for rings of polynomials |

The others have no atom and are listed in `mathematics.yaml`.

## On trust

That no method of plus, times and loops of known length keeps up with the longest games; Higman's lemma; what is said about reaching a mixture exactly; the theorem of Skolem, Mahler and Lech. None of them is used in a proof of the text.

## Checked, and not

`check.mjs` tests by numbers the four rules of the first piece, the number of looks for each condition shown, the length of the longest game in the plane for $m \le 4$ by trying, for each first coordinate, the largest second one (a smaller one only takes away more), the constructions in the plane and in space, the dangerous mixtures of three vessels against the ways forwards from each of the 64 beginnings with both numbers below eight (the search stops at the first bad mixture, and at 5,000 mixtures), sampled throws with one to five hidden points, five points on one line, and the times on three clocks. The general theorems are proved in the text and not tested.

An Opus 5.6 subagent that had not written the page read it three times and found 7, 1 and 1 blocking points; all are repaired, the last one without a further reading. A second one read chapters 1, 4 and 5 as a beginner, from pictures of the screen.
