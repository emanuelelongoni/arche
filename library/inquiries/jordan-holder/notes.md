# Notes on "Whichever way"

Written by Opus 5.6, 29 and 30 December 2026.

## Sources

Opened on 29 December 2026.

| Sentence | Source, and what was read |
|---|---|
| Newman 1942, the two names of the lemma, and Huet's short proof (1980) | [Newman's lemma](https://en.wikipedia.org/wiki/Newman%27s_lemma), an encyclopaedia; neither paper was opened |
| Dhar and the abelian sandpile | Dhar, [cond-mat/9909009](https://arxiv.org/abs/cond-mat/9909009), section 3.2, "The Abelian Property": "The mathematical treatment of the sandpile models relies on one simple property they possess" |
| Hölder 1889, the pieces themselves | [MacTutor, Hölder](https://mathshistory.st-andrews.ac.uk/Biographies/Holder/) |
| One rule, and its termination | [arXiv 2608.19397](https://arxiv.org/abs/2608.19397), 2026, sections 4.2 and 5.1, Open Problem 8 |
| The shape of the sand | Pegden and Smart, [arXiv 1105.0111](https://arxiv.org/abs/1105.0111), abstract and introduction. Levine, Pegden and Smart, [arXiv 1208.4839](https://arxiv.org/abs/1208.4839), abstract. Look for newer results before this goes online |
| The number of groups with ten pieces of two elements | the entry `grp.classification.eg-census-of-small-groups`, which reports it from the Small Groups Library |

The game with the heap of coins, the numbers on the board and the coins on a line are well known. The way from two first steps to the theorem of Jordan and Hölder is a known proof, which seems to be seldom told together with sand. None of it is claimed to be new.

## The library

| Theorem | Entry |
|---|---|
| Jordan and Hölder | `grp.series.jordan-holder` |
| A table for two | `grp.series.schreier-refinement` states the refinement for two series with at least one step each; that the pieces are the $Q_{ij}$ is `grp.homs.butterfly` |
| Prime factors | `grp.series.arithmetic-from-jordan-holder` |

## Neighbours

The seven readings of this inquiry hold the theorem with the table of intersections, the pieces of the cube, what the list decides, groups without last pieces, the refinement, and the number of ways. New here: the proof by two first steps, which is one argument for signs, sand, groups, subspaces and rows of letters; that following the pieces round three ways exchanges them; all rules that add up over normal subgroups; the refinement got by letting one whole way pass by one step of the other; the table for numbers and where it fails; the carry as glue. The assignment "When the order does not matter" of the readings has other examples (a bar of chocolate, letters that cancel).

## On trust

In the main line these facts of the library are used by link: the theorem on homomorphisms, the third isomorphism theorem, that subgroups of a cyclic group are cyclic, that the even rearrangements of five and of a hundred things form simple groups, that a commutative simple group has prime order, and the count of the groups with $1024$ elements. "Still open" reports without proof.

## Checked, and not

`check.mjs` tests: all results of the heap that can be reached, for the product with ten coins, for the sum with four and for the triples with one to eleven; the three tables of signs; 200 random plays for each heap of sand; the groups below the motions of the hexagon, that the steps in the picture are all steps, and the four ways; the table of two ways for all sixteen pairs; the moves of five cards; the table for numbers below 40; the carry for all digits, and for two and three digits that every table which fits gives a group; all tables for two digits from 0 to 2; random plays for the rows of letters and the coins on a line. It proves none of the general statements.
