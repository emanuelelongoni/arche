# Notes on "142857"

Written by Opus 5.6, 28 December 2026. Design: `order-of-element`.

## Sources

Opened or searched on 28 December 2026.

| Sentence | Source |
|---|---|
| Midy, Nantes, 1836 | [Midy's theorem](https://en.wikipedia.org/wiki/Midy%27s_theorem), opened |
| Fermat's belief, Euler 1732 | from memory |
| Bang 1886, Zsigmondy 1892 | [Zsigmondy's theorem](https://en.wikipedia.org/wiki/Zsigmondy%27s_theorem), **search**. Our proof for the base ten is written out; for other bases only the history is told |
| Pratt 1975; Lucas and Lehmer | from memory. The proofs are written out |
| The record $2^{136279841} - 1$, October 2024 | [GIMPS](https://www.mersenne.org/primes/?press=M136279841): **search**. No newer one was found. Look again before this goes online |
| The cat, Dyson and Falk 1992, $150$, $74$ and the $57$th step | [Arnold's cat map](https://en.wikipedia.org/wiki/Arnold%27s_cat_map), opened; the numbers were calculated again |
| The cube, 1260 | [Rubik's Cube group](https://en.wikipedia.org/wiki/Rubik%27s_Cube_group), opened |
| Burnside 1902, exponents 3, 4 (1940), 6 (1957), Novikov and Adian 1968, five open | [Burnside problem](https://en.wikipedia.org/wiki/Burnside_problem), opened |
| $5^{34}$ | **search**, a pull request that names Havas, Wall and Wamsley |
| Grigorchuk 1980 | the year from memory; the group is `grp.amenable.grigorchuk` |
| An infinite group with finitely many rules, autumn 2026 | [OpenAI's list](https://github.com/openai/math/blob/main/CONTENTS.md), number 247, its summary. Look again before this goes online |

## Theorems

| Here | Atom | |
|---|---|---|
| Three, four, six | `grp.linear.crystallographic-restriction` | near: there for turns of a lattice, here for all whole-number tables |
| Grigorchuk's group | `grp.amenable.grigorchuk` | linked. Our description of the switches by counting ones is the same map, tested in `check.mjs` |
| Primes that leave $1$ | `nt.primes.one-mod-n` | linked, used in try choose |
| An element of each order that divides $p - 1$ | the reading on units modulo a prime | used in try choose, "you may use" |
| Squares modulo a prime | `nt.reciprocity.euler-criterion` | used in try converse, "you may use" |

All other statements are in `mathematics.yaml`, without a certificate so far.

## Checked, and not

`check.mjs` tests by numbers: the rings, halves and thirds for all primes up to 120 and the lengths up to 700; the factors; the fraction $P$ for all lengths up to 120, and the nineteen ones; the law on one long element up to 200; Lucas and Lehmer for all primes up to 127; the cat for five pictures and its order up to $N = 200$, the half way for all primes up to 200; the rules for all beginnings from $-9$ to $9$, and the law on $1, 2, 3, 4, 6$ for all tables with entries up to $4$; the three orders for all choices from 2 to 9; the group with 27 elements; the switches on all rows of eight digits; the problems. The proof for 27 and the statement on infinite rows are argued and not calculated.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust. What is told of Burnside's question beyond the exponents 2 and 3 is history, and no argument needs it.
