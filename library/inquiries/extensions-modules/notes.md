# Notes on "Six screws"

Written by Opus 5.6, 30 December 2026. Not yet reviewed by GPT-6.3 Astra. No certificate has been written for the claims in `mathematics.yaml`.

## What it adds

The seven readings `dev.mod.glue.*` say what an extension of modules is, how extensions of $\mathbb Z/m$ are told apart, added, pulled back and pushed out, and when one splits. `dev.mod.sequences.sections.two-small-clocks` and `dev.grp.sections.cocycle.square-roots` measure how a section fails. This page asks a question that none of them asks: how well can one choose when one cannot choose perfectly? New are the regular columns with their mirror images and the class as something one sees, the number $v$ in the law on equal groups with an octagon and a star, the least number of carries for ten digits, the proof that $n$ copies of a table are free by adding up rows, the theorem on two ninths with its proof by a vote, the seven ribbons with a place where the steps are turned round, and the game of halving, where every finite part has a perfect choice and the whole has none.

Beside other long pages: `varieties` lets three solutions vote at each place, and the vote is an operation that a puzzle keeps. Here the places vote on one value, and the proof counts pairs. `impossible-brooch` and `small-specimens` use a glide, and do not classify ribbons. The atoms `grp.carry.*` compute the table for $C_4$ and $C_2 \times C_2$ over $C_2$ and the change of a table by a choice; they are not repeated.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| At least $25$ of $100$ carries, two ninths, the open problems | Diaconis, Shao, Soundararajan, [arXiv 1309.0434](https://arxiv.org/abs/1309.0434): Proposition 2.1, Theorem 1.3 and section 7 |
| Linear rules and answers that may be false | the same paper names Ben-Or, Coppersmith, Luby and Rubinfeld for the bound $\frac29$, and Blum, Luby and Rubinfeld for the test |
| The eleven screw axes | [Wikipedia, Screw axis](https://en.wikipedia.org/wiki/Screw_axis) |
| Quartz in two kinds, with $3_1$ and $3_2$ | [Wikipedia, Quartz](https://en.wikipedia.org/wiki/Quartz). Which of them is called left is told differently in different places, so the text does not say it |
| $3.6$ building blocks for a turn, $100$ degrees | [Wikipedia, Alpha helix](https://en.wikipedia.org/wiki/Alpha_helix) |
| $17$ and $230$ kinds, Fedorov and Schoenflies | [Wikipedia, Space group](https://en.wikipedia.org/wiki/Space_group) |

## Theorems

| In the text | Atom | Compared |
|---|---|---|
| Multiples of the greatest common divisor | `nt.division.linear-equation` | part (a) |

The laws of the page were not found as atoms in this form and stand in `mathematics.yaml`.

## On trust

The numbers $17$ and $230$ and what is said of crystals, proteins and the open problem are told with their sources. No argument uses them.

## Checked, and not

`check.mjs` tests by calculation: which lifts bring each of the six columns to itself, the number of pure turns and the heights for up to $23$ places, the law on equal groups for these, $45$ and $25$ carries and that thousands of random choices of digits have at least $25$, the row sum, $nf$ free for random tables, the vote for random choices with less than two ninths, the example with exactly two ninths, that the motions of the piece give seven kinds of ribbons, the good first numbers for up to twelve days, and the numbers of the last problems. The general theorems are proved in the text and not tested.
