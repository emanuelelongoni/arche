# Notes on "Sealed envelopes"

Written by Opus 5.6, 2 January 2027. A draft: no second and third pass, no certificate, no independent review. The design is `proof-objects`. The readings build the language of proofs and programs, and say what equality is in it. They do not count the proofs of a statement, do not say what a detour is good for, do not let a proof take something back, and do not use proofs to find a map between sets. That is what stands here.

## Sources

Opened on 2 January 2027. "In a search result" means that only the extract was read.

| Sentence | Source |
|---|---|
| Curry 1934; Howard 1969 | [Curry–Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence) |
| Hilbert's problem on simplicity, found in 2000 by Thiele | [Hilbert's twenty-fourth problem](https://en.wikipedia.org/wiki/Hilbert%27s_twenty-fourth_problem) |
| The bargain | Wadler, [Call-by-value is dual to call-by-name](https://homepages.inf.ed.ac.uk/wadler/papers/dual/dual.pdf); retold, with our sum and our words |
| Seven trees: Lawvere's remark, Blass 1995 | [arXiv math/9405205](https://arxiv.org/abs/math/9405205), the abstract |
| All proofs become equal: Lafont | Appendix B.1 of Girard, Lafont, Taylor, *Proofs and Types*, as told in [arXiv 1504.03380](https://arxiv.org/abs/1504.03380), in a search result |
| Short proofs for all, Cook and Reckhow, 1970s | [Proof complexity](https://en.wikipedia.org/wiki/Proof_complexity), in a search result |
| Hundreds of proofs of the theorem of Pythagoras | [Pythagorean theorem](https://en.wikipedia.org/wiki/Pythagorean_theorem): one book has 370 |

The list of moves for the coins, the count of uses in `kays` and the trees with two kinds of knots were worked out here.

Look again before the page goes online: both open questions.

## Theorems

| Here | Entry |
|---|---|
| Detours can be taken away, in any order, with one end | `logic.lambda.normalisation`, linked. The entry is about recipes alone. That it holds with pairs is well known, and no step of ours uses it for more than recipes |
| A proof of "or" is a box with a label | `logic.lambda.disjunction`, linked |
| Pictures with states suffice | `logic.lambda.kripke`, linked |
| What is true for all choices of true and false has a proof of its double negation | `logic.lambda.glivenko`, linked |

All other theorems are in `mathematics.yaml`, open.

## On trust

Nothing that a proof here rests on. Told as news and not used: that detours go away also with pairs and labels, Lafont's remark for classical proofs in general (the example is given in full), the equivalence with a question on machines is not mentioned.

## Checked, and not

`check.mjs` calculates the words "twice", goes through all ways to know two letters on the five states, plays the eighteen moves, and searches through all positions with at most seven coins (none of the squares 0, 2 to 6) and for the shortest play with three coins. No other person has read the mathematics.
