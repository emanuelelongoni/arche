# Notes on "Mixed solutions"

Written by Opus 5.6, 30 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3613. No certificate has been written for the claims in `mathematics.yaml`.

## What it adds

The five readings `dev.alg.corners.*` ask what one term does for a whole class of algebras: $p(x, y, y) = x$ and $p(x, x, y) = y$, or a majority. This page asks what one operation does for a puzzle. Operations that preserve the constraints (polymorphisms) decide which conditions can be made from others. They also divide the boxes into those with a proved polynomial method and those that are NP-hard. New beside the readings: closure under the minimum, the method that never takes back, the short list of solutions, the puzzle whose solutions are the operations, Arrow's theorem as a sentence about one relation, the theorem of Schaefer with a complete proof of the algebraic part, and the statement for finitely many values.

Beside other long pages: `hard` in pull request 2177 has cards with two and three wishes, arrows for two wishes, translations between problems and NP. Its task `horn` has the method of switching on what must burn, for the cards "if … then". Here the same method is shown for every card that the rule "both" keeps, and that these are the same cards is proved. The other proofs of `hard` are not repeated. The page takes from there only the fact that the problem for all cards about lamps is hard, by a link to an atom. `helly` in the same pull request lets a vote find a common point; here this is one link to an atom. The library has Arrow's theorem with three proofs, `comb.choices.arrow.proof-by-decisive-sets`, `.proof-by-a-pivotal-voter` and `.proof-by-fourier-analysis`. The proof here goes through strong sets as well, but with rows of three answers, and it is used again for the card "exactly one" and for the two kinds of boxes.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| Arrow 1951; Condorcet 1785; Black 1948 | [Stanford Encyclopedia of Philosophy, Arrow's Theorem](https://plato.stanford.edu/entries/arrows-theorem/) |
| Schaefer 1978, the six conditions | [Wikipedia, Schaefer's dichotomy theorem](https://en.wikipedia.org/wiki/Schaefer%27s_dichotomy_theorem) |
| Bulatov 2017, Zhuk 2017; the conjecture is by Feder and Vardi, and the border by algebraists | [arXiv 1703.03021](https://arxiv.org/abs/1703.03021), [arXiv 1704.01914](https://arxiv.org/abs/1704.01914), abstracts |
| A fast method for the winner's rule and its relatives, by Bulatov | [arXiv 1104.4993](https://arxiv.org/abs/1104.4993) by Chen, Dalmau and Grußien credits him; his own paper of 2006 was not seen; it also follows from the theorem of 2017 |
| Five colours for a map that can be coloured with three | [arXiv 1811.00970](https://arxiv.org/abs/1811.00970), abstract |
| Six colours: not known in February 2026, claimed in September 2026 | [arXiv 2602.05904](https://arxiv.org/abs/2602.05904) of February 2026 says in its introduction that five colours remain the best known hardness result assuming only P ≠ NP; opened on 30 December 2026. The manuscript of September 2026 that the text links claims the result for every fixed number of colours. In December 2026 we knew of no independent confirmation, so the page calls the question neither open nor settled. Look again before the page goes online |
| The law "Made or prevented" | known since the end of the 1960s; no name is given in the text, since the first papers were not seen |

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| If any two meet, all meet | `alg.corners.common-point` | the same |
| Cards with a vote are cards about two | `alg.corners.pairs`, `alg.corners.eg-two-values` | the first for a variety; the operation $m$ on a finite set gives the algebra |
| Cards kept by $x + y + z$ are linear equations | `alg.corners.eg-two-values` | the atom is for relations that are not empty, with at least two places; the text treats one lamp and the empty relation itself |
| Arrow for more than three | `comb.choices.arrow` | the atom has any number of alternatives from three on |
| 3-SAT is NP-complete | `logic.complexity.three-sat` | cited |
| No method for equations in whole numbers | `logic.diagonal.mrdp` | cited |
| Rules with infinitely many voters | `top.compact.ultrafilter` | part (a), used for the sets with finite complement; the rest is proved in the text |

## On trust

The theorem of Bulatov and Zhuk is told as history, with its sources, and no argument uses it. The same holds for the method for the winner's rule and for the result on five colours.

## Checked, and not

`check.mjs` tests by calculation: the four piles, the darkest solution for random piles, the shape of the cards that "both" keeps for all sets of rows of three lamps, that with all conclusions nobody gets stuck in the three timetables, the list of odd sums and how it changes with a card, the rules with three places for every condition on three lamps against the law "Two kinds of boxes", Arrow's theorem for three voters over all triples of rules, and the conditions made from "exactly one" and "exactly two". The general theorems are proved in the text and not tested.

An Opus 5.6 subagent that had not written the page rederived every law, task and answer. It found $8$ blocking points around the central proofs: pairs struck out one at a time, the sentence about sets without its rule, the edges of the day, $xy^{-1}z$ in the middle place, cards about any number of lamps in the theorem of Schaefer, and three sentences of the last answer. A second subagent read chapters 1, 3, 5, 6 and 7 as a beginner, from pictures. Both lists were worked in. The first reader read the corrected places again, found three new sentences that claimed too much, and these were repaired with its own words.
