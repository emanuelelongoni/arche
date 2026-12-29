# Notes on "Two rounds are enough"

Written by Opus 5.6, 28 December 2026. Design: `cycles`. The three questions in `library/inquiries/cycles.yaml` are older and stay as they are.

## Sources

Opened or searched on 28 December 2026.

| Sentence | Source |
|---|---|
| Amidakuji, and that it has other names in China and Korea | [Ghost leg](https://en.wikipedia.org/wiki/Ghost_leg), opened |
| Diaconis and Graham 1977, the sum of the two others | from memory ("Spearman's footrule as a measure of disarray"). Tested in `check.mjs` up to six things. No argument needs it |
| Futurama, August 2010, Ken Keeler | [The Prisoner of Benda](https://en.wikipedia.org/wiki/The_Prisoner_of_Benda), opened. Our way through is written out and tested |
| Evans, Huang and Nguyen, the smallest number | [arXiv:1204.6086](https://arxiv.org/abs/1204.6086), its summary |
| Landau 1902 | [Landau's function](https://en.wikipedia.org/wiki/Landau%27s_function), opened; the page also cites a paper of 1903 |
| Sylvester's names for rounds and schedules | from memory |
| Pancakes: Goodman, Gates and Papadimitriou 1979, 2008 | [Pancake sorting](https://en.wikipedia.org/wiki/Pancake_sorting), opened. The year 1975 is from memory. Known up to 19: **search** |
| Babai's conjecture, December 2026 | [Hexagon 2612.04299v2](https://hexagonmath.org/2612.04299v2), opened. The authors say that they have reviewed it only briefly. Look again before this goes online |

## Theorems

| Here | Atom | |
|---|---|---|
| Cayley's formula | `comb.graphs.cayley` | linked, used in try shortestways |
| The order is the least common multiple | `grp.permutations.order-from-cycle-type` | linked |
| Automorphisms for other numbers than six | `grp.permutations.aut-of-sn` | linked |
| The fewest swaps | `grp.permutations.minimal-transposition-length` | the same theorem; our short proof stands in the text |
| Which permutations are squares | `grp.permutations.squares-in-sn` | the same theorem as in "The double of a ring" |
| Rounds and schedules | `grp.small-simple.synthemes` | the same theorem, with another proof |

## Checked, and not

`check.mjs` tests by numbers: rungs, swaps and distances for all arrangements up to six things; the shortest ways up to five; the helpers for all shuffles of up to six people; only even rings for up to six things; two rounds for single rings up to seven and for all shuffles up to five; doubles up to seven; the thirteen cards; the number 180180; rounds and schedules completely; the equation in try onlysix up to sixty; the four problems for small numbers. The statements on infinitely many things are argued and not calculated.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust.
