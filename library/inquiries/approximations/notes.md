# Notes on "Enough digits"

Written by Opus 5.6, 2 January 2027. Design `approximations`. A first draft in the sense of docs/quality: no second session has lifted it yet.

The readings of this design build continued fractions, the best fractions of an irrational number and the numbers with digits to the left. The text asks when an approximation is *enough*: a gap between the numbers in question, and an error smaller than the gap. It follows this through decimals, remainders, last digits, solutions of equations and sums of roots, to the place where no gap exists.

The sentence for a friend: as soon as the error is smaller than the gap, the approximation is the number.

Turned down: 90625 and the counter that turns back (the reading `digits-to-the-left`), one fraction near two things at once (`who-pays`), Farey and Stern (`circles`), 142857 and its circle (`order-of-element`), Euler's constant (`irrational`).

## Sources

| Sentence | Source |
|---|---|
| The test for means, Brown and Heathers 2016 | [Wikipedia, GRIM test](https://en.wikipedia.org/wiki/GRIM_test), read |
| The sum for pi, Plouffe 1995, by a computer search | [Wikipedia, Bailey-Borwein-Plouffe formula](https://en.wikipedia.org/wiki/Bailey%E2%80%93Borwein%E2%80%93Plouffe_formula), read |
| Colson 1726, Cauchy 1840 (title: Sur les moyens d'éviter les erreurs dans les calculs numériques) | [Wikipedia, Signed-digit representation](https://en.wikipedia.org/wiki/Signed-digit_representation), read |
| Avizienis 1961 | the entry of the paper in D. J. Bernstein's bibliography (title, year, pages); the paper itself was not opened |
| Rounding e^x for 113 binary digits: 297.11 times 113 from general theorems, 11 times 113 + 1 for x from 1/4 to 1/2 | [arXiv 2606.04858](https://arxiv.org/abs/2606.04858), version 2 of 2 November 2026, read: abstract, introduction, section 7.1 |
| Sums of roots, bounds and the question | [Open Problems Project, Problem 33](https://topp.openproblem.net/p33), read |

**This will date:** both points of "Still open". On 2 January 2027 a search found no solution of Problem 33; arXiv 2611.34535 (November 2026) reduces the comparison to other problems and does not solve it. Nothing on either in the list of contents of openai/math.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Fractions keep their distance; A remainder and a promise; the rule of Euclid for it | none that we found; near `nt.units.half-square` (for irrational numbers only) | proved here |
| One fraction is the simplest | none that we found; `nt.continued-fractions.best` is about one number | proved here |
| Doubling of digits | near `nt.padic.hensel` | proved here in one line |
| One list, two homes | near `nt.padic.hensel`, `nt.padic.squares` | proved here without p-adic numbers |
| Solutions keep their distance; Four roots | near `nt.approx.liouville` | proved here |
| The sum for pi | none | proved here |
| Adding from the left; No question with two answers | none that we found | proved here |
| e^x is irrational for a fraction x other than 0 | `nt.transc.values` | linked, only in "Still open" |

## On trust

Nothing. What is told from sources carries no argument.

## Checked, and not

`check.mjs` tests: the numbers of people for 44.19 and 36.4 per cent and for the mean 5.19, the simplest fraction in some 900 intervals, the rule of Euclid for all small fractions modulo 1009, 10007, 1000 and 360, the count of 60 per cent, division by 3, the steps for five denominators, the two homes up to twelve terms, the lists of quadratic equations, the two laws on distances for small bounds, the formula for pi, the addition for every pair of digits, and the numbers of the problems. Nobody has reviewed the mathematics independently, and no claim has a certificate. Chromium only.
