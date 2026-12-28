# Notes on "Fifteen and sixteen"

Written by Opus 5.6, 27 December 2026. Design: `small-groups`.

## Sources

Opened on 27 December 2026. The papers of Cayley, Hölder, Erdős, Higman, Sims and Hamilton were not opened. What is said of them comes from the texts named here.

| Sentence | Source |
|---|---|
| Cayley 1854, and three groups with six elements in 1878 | [K. Conrad, Groups of order 4 and 6](https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsorder4and6.pdf). That he counted $Z_6$ and $Z_2 \times Z_3$ separately is Conrad's reading ("it appears he thought"), and the text says "it seems" |
| The numbers of kinds up to 2047; 14 for 16, 2 for 1023, 4 for 1025; 423 171 191 for all orders below 2048 except 1024; the share 0.285 of calm numbers up to $10^8$; 3 first at 75, 7 at 375; 2048; the conjecture | [Conway, Dietrich, O'Brien, Counting groups: gnus, moas and other exotica](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf), 2008 |
| 49 487 367 289 kinds with 1024 elements, corrected in 2021 | Burrell, On the number of groups of order 1024, [doi](https://doi.org/10.1080/00927872.2021.2006680): seen in the reference list of Wikipedia, [p-group](https://en.wikipedia.org/wiki/P-group), and with its number and abstract as **search**. The paper of 2008 still has 49 487 365 422 |
| Erdős 1948, the share of numbers with one kind | [OEIS A003277](https://oeis.org/A003277): the $n$-th such number is about $e^\gamma n \ln\ln\ln n$. So the share is about $e^{-\gamma}/\ln\ln\ln n$, and $e^{-\gamma} = 0.5615$ |
| Higman and Sims, $\frac2{27}n^3$ | the paper of 2008, section 4 |
| It is conjectured, not proved, that almost all finite groups have $2^n$ elements | [p-group](https://en.wikipedia.org/wiki/P-group), called folklore there |
| Hamilton, October 1843, canal and bridge | [MacTutor, Hamilton](https://mathshistory.st-andrews.ac.uk/Biographies/Hamilton/) |

The mattress is known from an essay by Brian Hayes, "Group Theory in the Bedroom" (American Scientist). The server of the magazine did not answer, so the essay was not opened and the text does not name it. The open questions should be looked at again before this goes online: a later search did not find the exact number for 2048.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. No certificate was compared. "Named" means: the design or a reading names this atom for the statement, and the statement was not read word by word.

| Here | Atom | |
|---|---|---|
| The order divides | `grp.cosets.lagrange` | named |
| Looks | `grp.actions.class-size-is-centraliser-index` | named |
| Twice a prime | `grp.classification.order-2p` | same statement; our proof does without Cauchy's theorem |
| Two primes | `grp.sylow.order-pq`, `grp.sylow.order-pq-structure` | same numbers of kinds; our proof counts looks instead of Sylow subgroups |
| Only clocks | `grp.classification.cyclic-orders` | same statement; the proof by a smallest failure is of the same kind as in the reading |
| Two numbers | no atom looked for | the groups with a clock as one half, by $t$ and $c$ |
| Up to fifteen | `grp.classification.order-up-to-15` (and `order-8`, `order-12`) | same list; our proofs for 8 and 12 go by $t$ and $c$ |
| The tetrahedron is the only one without an element of order 6 | `grp.classification.order-12-normal-sylow` | follows from it; ours uses the four rows of a group with three elements |
| Condition for the brackets | `grp.sections.cocycle` | same equation; ours only for the trivial look |
| Every rule is good | no atom looked for | |
| Forty-seven billion, and the growth $\frac2{27}n^3 - \frac49n^2$ | no atom looked for | the count is Higman's idea in its simplest case |
| The same orders with sixteen elements | `grp.zoo.smallest-equal-order-statistics` | same statement |
| Five eighths | `grp.cosets.commuting-probability` | same bound; the atom also says when it is reached |

Not proved in the text: that a group with nine elements is commutative (linked), that an equation of degree $m$ has at most $m$ solutions modulo a prime (said in a hint), and, marked *On trust*, the results of Erdős and of Higman and Sims, and that the twist of a single full turn cannot be undone.

## On trust

Still without a proof in the text or in the library:

1. Erdős: the share of the calm numbers tends to 0, and how slowly.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `grp.linear.su2-covers-so3`, `top.coverings.homotopy-lifting`.

Told as history, with the source in the text, and no argument leans on it: Higman and Sims ([p-group](https://en.wikipedia.org/wiki/P-group)).

New in the text on 28 December 2026: that a single full turn of the straps cannot be undone, from `grp.linear.su2-covers-so3`. That the lifted number changes without a jump is `top.coverings.homotopy-lifting`, for the covering of `ring.clifford.spin`.

## Checked, and not

`check.mjs` tests by numbers: the mattress and the seat, calm numbers against Euler's function and against the table of 2008, the rings and the group with 21 elements, all 35 clubs, the law of the two numbers for all $m$ from 2 to 9, the kinds with 8 and 12 elements that have a clock as one half, the five boxes, the tetrahedron, the carries with both kinds of digits, all rules for two switches and one lamp, that switches and lamps give 8 kinds with 16 elements (told apart by a finer list of numbers; a separate count of the full rules up to a change of names, not kept in the folder, gives 4, 3 and 1 as well), every number of the count for 1024, that our bounds stay below the known numbers for $2^3$ to $2^{10}$, and the closing problems.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps. Every chapter was opened with all answers unfolded, in Chromium only.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
