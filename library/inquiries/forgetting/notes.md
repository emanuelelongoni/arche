# Notes on "Backwards"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026.

| Sentence | Source |
|---|---|
| Finite lattices as intervals of subgroups: a negative answer, September 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf), a [second one](https://github.com/openai/math/blob/main/preprints/Finite-Congruence-Lattices-Characterization-and-Undecidability-September-24-2026/paper.pdf) (abstracts) and the [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/206.md), which leaves the conclusions on groups out. By Pálfy and Pudlák a negative answer for algebras gives one for groups. William DeMeo's [account of 7 October 2026](https://williamdemeo.org/blog/openai-flrp-claim/), the first part read: Sections 2, 8, 9 and 10 were checked by AI models, Theorem 3.2 (Sections 3 to 7) was not, and he says that this is not a referee's verification. Read on 28 December 2026; no full review was found. **This will date** |
| The numbers of Dedekind, 1897, the ninth found in 2023 by two groups, the tenth not known | the article on the Dedekind numbers in Wikipedia (December 2026); Jäkel, [arXiv 2304.00895](https://arxiv.org/abs/2304.00895); Van Hirtum and others, [arXiv 2304.03039](https://arxiv.org/abs/2304.03039), pages with the abstracts |
| Birkhoff's theorem | the article in Wikipedia, with its references to a paper of 1937 |
| Linnainmaa 1976, several people at about that time | the article on automatic differentiation in Wikipedia, which cites Griewank: suggested since the late 1960s, the inventor is unknown |
| Pictures between two subgroups, Pálfy and Pudlák 1980 | [Congruence lattices of finite algebras and intervals in subgroup lattices of finite groups](https://math.hawaii.edu/~ralph/Classes/619/PalfyPudlak.pdf), introduction and Theorem 2: every finite lattice belongs to a finite algebra if and only if every finite lattice is an interval of subgroups of a finite group. This compares the two questions and not the single lattices |

Union-closed sets: open according to `entropy` and to a search on the same day. Look at all of "Still open" again before the text goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Titles were compared, not every word, and no certificate was looked at. The mirror sentence is `cat.duality.principle`; sums, products and their opposites are in `cat.square.opposite` and `cat.duality.co-notions`. $V - E + F$ is told in `homology`; here the two trees of a maze are shown by counting. The transpose of a table is the subject of the reading `dev.lin.dual.transpose.all-lamps-on`.

`mathematics.yaml` lists what no atom was found to hold. The structure of finite commutative groups is used and said to be used.

Nothing is on trust. That there are translations of all questions about the numbers that belong to no number (free ultrafilters) is proved from Zorn's lemma, `grp.order.zorn`, as in `top.compact.ultrafilter`, part (a). That it cannot be proved without some form of choice is not said in the text.

## Checked, and not

`check.mjs` tests by numbers all tables of questions from three houses to two guests, 200 random plans with their states, maps of small plans against translations of states, 3,000 random mazes, the bill, the slopes of 200 random calculations, the divisors of 60, the subgroups of five groups with their partners, the rules for three and four votes, and the slack. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece and brought it to its goal. Safari, Firefox and a real phone were not tried. The claims in `mathematics.yaml` have Lean certificates by GPT-6.3 Astra (28 December 2026), compared with the claims by Opus 5.6. Nobody has reviewed the text independently.
