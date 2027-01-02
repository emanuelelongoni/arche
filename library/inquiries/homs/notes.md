# Notes on "What gets through"

Written by Opus 5.6, 28 December 2026. Design: `homs`.

## Sources

Opened on 28 December 2026, unless marked.

| Sentence | Source |
|---|---|
| Messenger with five cups, trees of depth $d$, $4^d$ | [Barrington's theorem](https://en.wikipedia.org/wiki/Barrington%27s_theorem), which gives the journal version of 1989. The year 1986 is that of the conference (STOC), from memory |
| AND with four cups and $2^{c\sqrt n}$ visits; three cups; the conjecture of 1990 | A. Weiß, [Hardness of equations over finite solvable groups under the exponential time hypothesis](https://arxiv.org/abs/2002.10145), section on G-programs: Corollary 9, Example 10. It says that $S_4$ is the smallest group to which the exponential lower bound of Barrington, Straubing and Thérien does not apply |
| Coppersmith's example, share $\frac29$ | called a folklore counterexample due to Coppersmith in [arXiv 2405.18998](https://arxiv.org/abs/2405.18998). The paper of Ben-Or, Coppersmith, Luby and Rubinfeld (ECCC 2004/052) did not open (the server gave an error), so the text says only that they studied the question |
| Blum, Luby, Rubinfeld, around 1990 | from memory (STOC 1990, journal 1993) |
| Higman 1951 | [Higman group](https://en.wikipedia.org/wiki/Higman_group) |
| Freivalds | from memory |
| Marton's question | Gowers, Green, Manners, Tao, [arXiv 2311.05762](https://arxiv.org/abs/2311.05762) |

The puzzle with the coins and the friend is well known (usually with a chessboard and a prisoner), and so is the bound that the number of squares is a power of $2$.

## Theorems

| Here | Atom | |
|---|---|---|
| Kernel, equally blind everywhere, what is left | the reading `dev.grp.homs.first-isomorphism.dividing-out-the-kernel` and its atoms | proved in the text |
| All or nothing | `grp.permutations.an-simple` | our proof goes by a commutator with a round of three |
| And | `grp.layers.five-objects`, on `claude/inquiry-uniform-fibres` only | to be linked when it is in this tree |
| No equation for all | `grp.free.residually-finite` | same idea, with the number of points |
| Four in a circle | `grp.free.higman-relations-no-finite-quotients` | proved in the text |
| Three in a circle | `grp.free.higman-three-generators-trivial` | linked |
| $h^N = 1$ | `grp.cosets.order-of-element-divides` | linked |
| No method for all groups | `grp.undecidable.novikov-boone` | linked |
| Nearly is nearly | `comb.boolean.linearity` is the case of bits | ours for all finite groups |
| Three quarters | `grp.self.three-quarters`, on the other branch only | proved in the text |

## On trust

Nothing. Told as history, with the source in the text, and no argument leans on it: Barrington's theorem for trees, Ben-Or and others on the share $\frac29$, Higman's infinite group, Weiß, Barrington, Straubing and Thérien, Gowers, Green, Manners and Tao.

## Checked, and not

`check.mjs` tests by numbers: the two checks for all numbers below 5000, all boards with sixteen coins, detours for random machines, all $3^9$ maps of the piece with the table against the law, the votes in the group of the moves of four cards, what is forgotten with three to six cards, every step of the proof of "All or nothing", all pairs of rounds with five cups, the walks for 1, 2, 4 and 8 switches in all positions, the repeated commutators for three, four and five cups, all reduced words with at most seven letters, four in a circle among the moves of five things, and the closing problems.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, in Chromium only.

Read again before this goes online: "Four cups" and "When the test mostly fails". The list of github.com/openai/math had nothing on either on 28 December 2026.
