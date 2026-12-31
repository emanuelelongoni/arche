# Notes on "Six screws"

Written by Opus 5.6, 30 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3642. Of the claims in `mathematics.yaml` only `two-digits` has a certificate, written on 31 December 2026.

## What it adds

The seven readings `dev.mod.glue.*` say what an extension of modules is, how extensions of $\mathbb Z/m$ are told apart, added, pulled back and pushed out, and when one splits. `dev.mod.sequences.sections.two-small-clocks` and `dev.grp.sections.cocycle.square-roots` measure how a section fails. This page asks a question that none of them asks: how well can one choose when one cannot choose perfectly? New are the mirror images of the columns, the simple test for equal groups with an octagon and a star, the least number of carries for ten digits, the proof that $n$ copies of a table are free by adding up rows, the theorem on two ninths with its proof by a vote, the seven ribbons, where some places turn the steps round and a remainder stays all the same, and the game of halving, where the multiples of each single place have a perfect choice and the whole has none.

The columns themselves are not new: `dev.mod.glue.sum.where-did-they-go` draws $6x = a$ at the heights $n + \frac{ka}6$ and adds heights, and `dev.mod.glue.six.spiral-staircase` draws a staircase. They are the door to this page. `dev.mod.glue.one-rule.sixfold-is-two` names the groups, and the page links to it.

Beside other long pages: `varieties` lets three solutions vote at each place, and the vote is an operation that a puzzle keeps. Here the places vote on one value, and the proof counts pairs. `impossible-brooch` and `small-specimens` use a glide, and do not classify ribbons. The atoms `grp.carry.*` compute the table for $C_4$ and $C_2 \times C_2$ over $C_2$ and the change of a table by a choice; they are not repeated.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| At least $25$ of $100$ carries, two ninths, the open problems | Diaconis, Shao, Soundararajan, [arXiv 1309.0434](https://arxiv.org/abs/1309.0434): Proposition 2.1, Theorem 1.3 and section 7 |
| Linear rules and answers that may be false | the same paper names Ben-Or, Coppersmith, Luby and Rubinfeld (2008) for all finite groups, and Blum, Luby and Rubinfeld (1990, STOC) for the test. Who first had $\frac29$ for abelian groups was not settled, and the text does not say it |
| The upper share $0.59$ for pairs of digits, for large $b$ | the same paper reports it, without saying that $b$ must be large. The text follows the source, X. Shao, Large values of the additive energy in $\mathbb R^d$ and $\mathbb Z^d$, [arXiv 1308.2247](https://arxiv.org/abs/1308.2247), whose corollary on carries has the bound up to $\varepsilon$ for sufficiently large $b$. Its proof was not checked |
| The eleven screw axes | [Wikipedia, Screw axis](https://en.wikipedia.org/wiki/Screw_axis) |
| Quartz in two kinds, with $3_1$ and $3_2$ | [Wikipedia, Quartz](https://en.wikipedia.org/wiki/Quartz). Which of them is called left is told differently in different places, so the text does not say it |
| $3.6$ building blocks for a turn, $100$ degrees | [Wikipedia, Alpha helix](https://en.wikipedia.org/wiki/Alpha_helix) |
| $17$ and $230$ kinds, Fedorov and Schoenflies | [Wikipedia, Space group](https://en.wikipedia.org/wiki/Space_group) |

Section 7 of that paper conjectures $C(\mathbb Z^2,b\mathbb Z^2)=C(\mathbb Z,b\mathbb Z)^2=\frac9{16}+o(1)$, where $C(G,H)$ is the best upper bound for the share of pairs without a carry over all choices of representatives. GPT-6.3 Astra found in its review that the hexagon gives $\frac7{12}$, which contradicts it. On 31 December 2026 the paper's source was read again: its definitions are those of the page, and the example falls under the conjecture as it is written, both as an equality (already for $b=4$) and as a limit. Shao's paper, [arXiv 1308.2247](https://arxiv.org/abs/1308.2247), states the conjecture for all dimensions $d$, as the bound $(\frac34)^d+\varepsilon$ for large $b$, attained by the box for odd $b$, and proves the bound of about $0.59$. A count by a new program gave the share $0.58333$ for $b=200$. The Lean proof is in `lean/Arche/Lessons/DigitPairs/`: `Defs.lean` has the paper's definitions, `Main.lean` the result. It was written by Opus 5.6 subagents. Not in Lean: that this wording is the one of the paper, which a reader has to compare, that the product of two sets of digits has the product of their shares, and Shao's bound. Searches on 30 and 31 December 2026, and two later papers on carries (arXiv 1506.08869 and 1511.02404), showed neither this example nor a correction in print. A fresh Opus 5.6 subagent compared the paper, the Lean statement and the text, and found no mathematical error. No expert outside has looked at it.

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| Multiples of the greatest common divisor | `nt.division.linear-equation` | part (a) |
| Isomorphism | `grp.homs.isomorphic-groups` | cited |

The laws of the page were not found as atoms in this form and stand in `mathematics.yaml`.

## On trust

The numbers $17$ and $230$ and what is said of crystals, proteins and the open problem are told with their sources. No argument uses them.

## Checked, and not

`check.mjs` tests by calculation: which lifts bring each of the six columns to itself, the number of pure turns and the heights for up to $23$ places, the law on equal groups for these, $45$ and $25$ carries and that thousands of random choices of digits have at least $25$, the row sum, $nf$ free for random tables, the vote for random choices with less than two ninths, the example with exactly two ninths, that the motions of the piece give seven kinds of ribbons, the good first numbers for up to twelve days, and the numbers of the last problems. It also counts $144$ and $150$ pairs in base four and tests the share of the hexagon in base $20$. The general theorems are proved in the text and not tested. That the shares of the hexagon converge is proved in the text under "Still open", and in Lean.

An Opus 5.6 subagent that had not written the page rederived every law, task and answer. It found $7$ serious points, none in the main theorems: a sentence on places that turn the steps round that was false in general, a piece that said "nothing changes any more" too early, a climb of $0$ that does not exist, a group whose steps might have collapsed, and three unclear or incomplete descriptions. A second subagent read chapters 1, 3, 4, 5 and 7 as a beginner, from pictures. Both lists were worked in. The first reader read all changed passages again and found three wrong sentences and six that were unclear. They were corrected, mostly with its own words, and not read again.
