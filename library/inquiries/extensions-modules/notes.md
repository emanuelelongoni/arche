# Notes on "Six screws"

Written by Opus 5.6, 30 December 2026. GPT-6.3 Astra has reviewed it since 30 December 2026. Its reviews, and the writer's answers with the corrections, are on pull request #3642. Of the claims in `mathematics.yaml` only `two-digits` has a certificate, written on 31 December 2026.

## What it adds

The seven readings `dev.mod.glue.*` say what an extension of modules is, how extensions of $\mathbb Z/m$ are told apart, added, pulled back and pushed out, and when one splits. `dev.mod.sequences.sections.two-small-clocks` asks when there is a linear section. `dev.grp.sections.cocycle.square-roots` measures by how much a section that only chooses fails, and there the places may act on the steps. Its example multiplies them by $2$ and $4$ modulo $7$. A table for places that turn the steps round is worked out in `dev.grp.extensions.group-from-cocycle.one-equation-is-enough`. This page asks a question that none of them asks: how well can one choose when one cannot choose perfectly? New are the mirror images of the columns, the simple test for equal groups with an octagon and a star, the least number of carries for ten digits, the proof that $n$ copies of a table are free by adding up rows, the theorem on two ninths with its proof by a vote, the seven ribbons, where some places turn the steps round and a remainder stays all the same, and the game of halving, where the multiples of each single place have a perfect choice and the whole can have none.

The columns themselves are not new: `dev.mod.glue.sum.where-did-they-go` draws $6x = a$ at the heights $n + \frac{ka}6$ and adds heights, and `dev.mod.glue.six.spiral-staircase` draws a staircase. They are the door to this page. `dev.mod.glue.one-rule.sixfold-is-two` names the groups, and the page links to it.

Beside other long pages: `varieties` lets three solutions vote at each place, and the vote is an operation that a puzzle keeps. Here the places vote on one value, and the proof counts pairs. `impossible-brooch` and `small-specimens` use a glide, and do not classify ribbons. The atoms `grp.carry.*` compute the table for $C_4$ and $C_2 \times C_2$ over $C_2$ and the change of a table by a choice. Their tables are not repeated, but the page proves the change of a table in general, which contains `grp.carry.change`. For places on a ring, `grp.extensions.h2-of-cyclic` has the number that remains, its calculation from a row and the sum of the standard tables, and also allows that the places act on the steps.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| At least $25$ of $100$ carries, two ninths, the open problems | Diaconis, Shao, Soundararajan, [arXiv 1309.0434](https://arxiv.org/abs/1309.0434): Proposition 2.1, Theorem 1.3 and section 7. In Proposition 2.1 zero is one of the digits. The page adapts the proof and allows that it is not |
| Linear rules and answers that may be false | Ben-Or, Coppersmith, Luby and Rubinfeld, [Non-abelian homomorphism testing, and distributions close to their self-convolutions](https://people.csail.mit.edu/ronitt/papers/convd.pdf) (proceedings 2004, journal 2008), opened on 1 January 2027: all finite groups. Its introduction says that the writeup of Blum, Luby and Rubinfeld (1990) contains an argument by Coppersmith for $\frac29$ in abelian groups, and cites a personal communication of December 1989. That nobody had it earlier is not claimed |
| The share $\frac{42}{72}$ for three hexagons | D. Van De Ville and others, [Hex-splines](https://bigwww.epfl.ch/publications/vandeville0402.pdf), IEEE Transactions on Image Processing 13 (2004), Table I on page 765, order 3, site I. Opened on 1 January 2027. GPT-6.3 Astra found it |
| The upper share $0.59$ for pairs of digits, for large $b$ | the same paper reports it, without saying that $b$ must be large. The text follows the source, X. Shao, Large values of the additive energy in $\mathbb R^d$ and $\mathbb Z^d$, [arXiv 1308.2247](https://arxiv.org/abs/1308.2247), whose corollary on carries has the bound up to $\varepsilon$ for sufficiently large $b$. Its proof was not checked |
| The eleven screw axes | [Wikipedia, Screw axis](https://en.wikipedia.org/wiki/Screw_axis) |
| Quartz in two kinds, with $3_1$ and $3_2$ | [Wikipedia, Quartz](https://en.wikipedia.org/wiki/Quartz). Which of them is called left is told differently in different places, so the text does not say it. An earlier version said that the building blocks are not left or right. That holds for a regular tetrahedron. In real low quartz the unit of one silicon and four oxygen atoms is slightly distorted and was found to be chiral ([Yogev-Einot and Avnir 2004](https://doi.org/10.1107/S0108768104003647), abstract read) |
| $3.6$ building blocks for a turn, $100$ degrees | [Wikipedia, Alpha helix](https://en.wikipedia.org/wiki/Alpha_helix) |
| $17$ and $230$ kinds, Fedorov and Schoenflies | [Wikipedia, Space group](https://en.wikipedia.org/wiki/Space_group) |

Section 7 of that paper conjectures $C(\mathbb Z^2,b\mathbb Z^2)=C(\mathbb Z,b\mathbb Z)^2=\frac9{16}+o(1)$, where $C(G,H)$ is the best upper bound for the share of pairs without a carry over all choices of representatives. GPT-6.3 Astra found in its review that the hexagon gives $\frac7{12}$, which contradicts it. On 31 December 2026 the paper's source was read again: its definitions are those of the page, and the example falls under the conjecture as it is written, both as an equality (already for $b=4$) and as a limit. Shao's paper, [arXiv 1308.2247](https://arxiv.org/abs/1308.2247), states the conjecture for all dimensions $d$, as the bound $(\frac34)^d+\varepsilon$ for large $b$. The box for odd $b$ has the share $(\frac34+\frac1{4b^2})^d$, which tends to $(\frac34)^d$. For $d=2$ the paper proves the bound $1-\frac{3\sqrt3}{4\pi}+\varepsilon$ for large $b$. A count by a new program gave the share $0.58333$ for $b=200$. The Lean proof is in `lean/Arche/Lessons/DigitPairs/`: `Defs.lean` has the paper's definitions, `Main.lean` the result. It was written by Opus 5.6 subagents. Not in Lean: that this wording is the one of the paper, which a reader has to compare, that the product of two sets of digits has the product of their shares, and Shao's bound. Searches on 30 and 31 December 2026, and two later papers on carries (arXiv 1506.08869 and 1511.02404), showed neither this example nor a correction in print. In its third review, on 1 January 2027, GPT-6.3 Astra confirmed that the example contradicts both forms of the conjecture, checked the Lean proof with independent checkers, counted the pairs without a carry for the hexagon exactly for each base in one rule for the ties, and found the share of the hexagon, but not its use for digits, in a paper of 2004 (see the table above). A fresh Opus 5.6 subagent compared the paper, the Lean statement and the text, and found no mathematical error. No expert outside has looked at it.

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| Multiples of the greatest common divisor | `nt.division.linear-equation` | part (a) |
| Isomorphism | `grp.homs.isomorphic-groups` | cited |

The laws of the page were not found as atoms in this form and stand in `mathematics.yaml`.

## On trust

The numbers $17$ and $230$ and what is said of crystals, proteins and the open problem are told with their sources. No argument uses them.

## Checked, and not

`check.mjs` tests by calculation: which lifts bring each of the six columns to itself, the number of pure turns and the heights for up to $23$ places, the law on equal groups for these, $45$ and $25$ carries and that thousands of random choices of digits have at least $25$, the row sum, $nf$ free for random tables, the vote for random choices with less than two ninths, the example with exactly two ninths, that the motions of the piece give seven kinds of ribbons, the good first numbers for up to twelve days, and the numbers of the last problems `helix`, `fifths` and `gear`, but not those of `liar`. It tests both rules for a vote that is a tie. It also counts $144$ and $150$ pairs in base four and tests the share of the hexagon in base $20$. The general theorems are proved in the text and not tested. That the shares of the hexagon converge is proved in the text under "Still open", and in Lean.

An Opus 5.6 subagent that had not written the page rederived every law, task and answer. It found $7$ serious points, none in the main theorems: a sentence on places that turn the steps round that was false in general, a piece that said "nothing changes any more" too early, a climb of $0$ that does not exist, a group whose steps might have collapsed, and three unclear or incomplete descriptions. A second subagent read chapters 1, 3, 4, 5 and 7 as a beginner, from pictures. Both lists were worked in. The first reader read all changed passages again and found three wrong sentences and six that were unclear. They were corrected, mostly with its own words, and not read again.
