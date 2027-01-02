# Notes on "Half of yours"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source |
|---|---|
| Exactly equal in finitely many moves if and only if the number of glasses is a power of two | S. Chatterjee, P. Diaconis, A. Sly, L. Zhang, [A phase transition for repeated averages](https://arxiv.org/abs/1911.02756), Propositions 2.13 and 2.14, read there |
| The least number of moves for 2^m glasses, for a list that works from every beginning (the paper counts two updates of single nodes for each move) | G. Shi, B. Li, M. Johansson, K. H. Johansson, [When Do Gossip Algorithms Converge in Finite Time?](https://arxiv.org/abs/1206.0992v3), version 3 of November 2013, Theorem 1 and section 2.1.3. In versions 1 and 2 of June 2012, by G. Shi, M. Johansson and K. H. Johansson, the lower bound is a conjecture (Remark 1) |
| The two litres of water, the story of the pupil and the teacher, heat exchangers | E. Mishchenko, P. Pshenichka, [Reversible temperature exchange upon thermal contact](https://arxiv.org/abs/1702.08845), read there |
| The place where most of the mass is still in the wrong hands and the place where it is not; Bourgain's question around 1980; the experiment with ten million people | the paper of Chatterjee, Diaconis, Sly and Zhang, introduction and Theorems 1.1 and 1.2 (convergence in probability; their distance is twice our part in the wrong hands) |
| No connected network is essentially faster | R. Movassagh, M. Szegedy, G. Wang, [Repeated Averages on Graphs](https://arxiv.org/abs/2205.04535), Definition 1, Theorems 1 and 2 (the expected distance from the worst beginning; the bound is (1 - ε) n log2(n)/2 - O(n)) |
| Networks drawn by chance | D. Yao, L. Zhang, [arXiv 2609.25729](https://arxiv.org/abs/2609.25729), Theorems 1.1 and 1.2, version 2 of November 2026 (d fixed, in probability; time runs continuously there, with n/2 meetings per unit on average) |
| The time e log n / lambda is wrong in general | N. Gupta, [arXiv 2609.21215](https://arxiv.org/abs/2609.21215), Theorem 1. It refutes Conjecture 2 of Movassagh, Szegedy and Wang, for beginnings whose squares have the sum 1. Their Conjecture 1, for beginnings whose absolute values have the sum 1, is another one |
| The name of DeGroot's model | article on DeGroot learning of Wikipedia; his paper of 1974 was not opened |
| Like-minded: the rule, rest after finitely many steps, at most about n^3 and at least about n^2 steps | E. Wedin, P. Hegarty, [arXiv 1406.0769](https://arxiv.org/abs/1406.0769), introduction; A. Bhattacharyya, M. Braverman, B. Chazelle, H. L. Nguyen, [arXiv 1211.1909](https://arxiv.org/abs/1211.1909) |

**Look again before this goes online:** the two papers of September 2026 (Yao and Zhang; Gupta), and whether the gap between n^2 and n^3 is still open.

## On trust

Nothing in the main line. Told as history: the second half of the theorem of Chatterjee, Diaconis, Sly and Zhang (the first half is a task), the coming to rest of the like-minded, and everything under "What is still open". The half of the law "What sharing can do" that is due to Hardy, Littlewood and Pólya, the table as a mean of exchanges, the smallest quotient as an eigenvalue and the forgetting of a walk are linked to their entries.

## Calculated here

`check.mjs` tries: all beginnings below the stairs of the first piece; all orders of at most nine meetings for two and two parts. A separate run did the same for three and three parts with nine meetings (the file here stops at seven, to be quick).

## What it adds

The readings of this inquiry follow one walker on a fixed network. Here the water itself is moved, and the walk is only seen when the moves are read backwards. New against the readings: arithmetic of exact equality, majorisation, the exchange of temperatures, repeated averages, copying, and tables that depend on the numbers.

## Independent reading

An Opus 5.6 agent that did not write the text read it on 30 December 2026. It found no wrong theorem or proof, and ten places in the sentences around them and in what the pieces say. All were corrected. It also searched, without all orders, for better ways to exchange temperatures with 3 and 3 parts (15 meetings) and 4 and 4 parts (24 meetings), and found nothing below the value of the law.
