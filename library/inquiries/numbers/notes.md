# Notes on "Half a move ahead"

Written by Opus 5.6, 2 January 2027. A draft: no second and third pass, no certificate, no independent review. The design is `numbers`. The readings make the numbers in four steps, with pairs and sequences. Here one rule makes them all, and the rule comes from a game. The theorem on the value of a row is proved without the theory of Conway: a sum, a cost for every move, and a cheapest move.

## Sources

Opened on 2 January 2027.

| Sentence | Source |
|---|---|
| Conway, the end of games of Go, Knuth 1974, the name | [Surreal number](https://en.wikipedia.org/wiki/Surreal_number) |
| The game with the sticks is Conway's Hackenbush; finite ones give fractions with a power of two below, endless ones real numbers and more | [Hackenbush](https://en.wikipedia.org/wiki/Hackenbush) |
| Who wins on square boards up to 11 | [Domineering](https://en.wikipedia.org/wiki/Domineering) |
| Almost half a year, 2016 | [arXiv 1602.05404](https://arxiv.org/abs/1602.05404), read in a search result |

Look again before the page goes online: whether a rule for the boards with $n$ times $n$ squares has been found.

## Theorems

| Here | Entry |
|---|---|
| Only one way in which the real numbers can be | `ana.line.unique`, linked |
| Other fields with infinitely small numbers | `logic.nonstandard.hyperreals`, linked |

All other theorems are in `mathematics.yaml`, open.

## On trust

Nothing that the text builds on. That Conway's product makes a field is told as his theorem. It is stated in `mathematics.yaml` as `conway-product`, to be certified from a library that has it. The product of the infinite and the infinitely small number stands on it, and nothing else does.

## Checked, and not

`check.mjs` plays all sums of three rows with at most three sticks, and all sums of two rows with at most five and four sticks, and compares the winner with the value; the simplest number for all pairs of eighths from $-8$ to $8$; the product of all numbers with at most four sticks from the conditions alone; the cake up to 40 columns; the boards with dominoes up to 4 by 4; the walks to $\frac13$ and $\sqrt2$. No other person has read the mathematics.
