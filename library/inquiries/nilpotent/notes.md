# Notes on "Fair turns"

Written by Opus 5.6 in the night from 29 to 30 December 2026.

The question of the design is "How far is a group from commuting, and how is the distance measured?" The page asks it as "How much does the order matter?", first for words and then for groups. The thread is a definition of nilpotent groups without inverses and commutators: take turns, take turns at taking turns, and see after how many rounds nobody has an advantage.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| Prouhet 1851, Thue 1906, Morse 1921; the word is called after the last two | [Thue–Morse sequence](https://en.wikipedia.org/wiki/Thue%E2%80%93Morse_sequence) |
| Mal'cev, and independently Neumann and Taylor: nilpotent groups by identities without inverses | [arXiv 1511.05442](https://arxiv.org/abs/1511.05442), introduction of the paper, with the words $\lambda_n$, $\rho_n$ |
| Magnus 1935, a letter becomes one plus the letter | the survey [arXiv 2501.18306](https://arxiv.org/abs/2501.18306), Theorem 1.4.1, opened by the reviewer |
| Levi 1942, class at most 3 if each element commutes with its conjugates | quoted by a search from a paper on Engel groups; not opened. Look again |
| Rips 1972 for $n = 4$; 2018 an element of order 3 for $n = 7$; the claim holds for free groups | [arXiv 1803.09428](https://arxiv.org/abs/1803.09428), first page, replaced by [arXiv 1805.10894](https://arxiv.org/abs/1805.10894) of the same authors, which the page links; the abstract of Rips's paper as quoted by a search |
| Krasikov and Roditty, Dudík and Schulman: how long the pieces must be | introduction of [arXiv 2001.11218](https://arxiv.org/abs/2001.11218) |
| still open in October 2026 | [arXiv 2610.41110](https://arxiv.org/abs/2610.41110), the page with the abstract, and its introduction as quoted by a search. Look again before release |
| short words of great depth, $n^{1.44}$ | [arXiv 1610.09725](https://arxiv.org/abs/1610.09725), Theorem 1.1. A newer result was not found |
| equal sums of powers, known sizes | [Prouhet–Tarry–Escott problem](https://en.wikipedia.org/wiki/Prouhet%E2%80%93Tarry%E2%80%93Escott_problem) |

That words agree in all pieces up to length $k$ exactly if they are equal modulo the $k+1$st term of the lower central series is a theorem of Magnus and Witt. The page proves one half for all $k$ and the other for $k = 2$ and two letters. For larger $k$ it tells it as history, and no argument leans on it.

## On trust

Nothing in the main line. Reported without proof: the theorems of Rips, of Bartholdi and Mikhailov, of Levi, and the results under "What nobody knows". By a link to the library: the test with coprime orders for finite groups, $p$-groups are nilpotent, Cauchy's theorem, the values above one half.

## Theorems

| Claim | Atom |
|---|---|
| Class by centres and by commutators | `grp.nilpotent.central-series`, `grp.nilpotent.central-quotient-criterion` |
| Coprime orders commute | `grp.nilpotent.coprime-orders-commute` |
| The test for finite groups | `grp.nilpotent.finite-characterisation`, (a) and (g) |
| Groups with $p^n$ elements | `grp.nilpotent.p-groups-nilpotent` |
| A normal subgroup meets the centre | `grp.nilpotent.normal-meets-centre` |
| At most $\frac58$ of all pairs commute; the page proves it | `grp.actions.commuting-probability-bound` |
| Polygons | `grp.nilpotent.dihedral-nilpotent` |
| Puzzles with nails | `grp.letters.nails` |
| No word with at least one letter three times in a row | `top.symbolic.thue-morse` |

Certificates were not looked at for each.

## Neighbours

The nine readings of the inquiry have the lamps, the two series, depths on diagonals, orders of products, generating, the largest nilpotent normal subgroup, the test with two elements, words as areas, the share of commuting pairs and chains. The page repeats two short proofs from them, that coprime orders commute and the bound $\frac58$, because its thread needs them. The reading on the picture with two nails shows that the picture hangs; here it is shown how deep such words lie. "What do reduced words prove?" is left to the readings on free groups.

New here, as far as the library was searched: the definition by turns and its proof by centres, the counting of scattered pieces with one product, double exchanges, fair prices, the shortest deep words, counting on a clock.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text: fair orders, the law on three numbers for all words with at most eight letters, the shortest pairs of words ($2, 4, 7$; for $12$ that shorter pairs of $11$ letters do not exist, and that pairs of $12$ do), the turns up to six rounds (the first length at which the numbers of pieces differ, the difference for $ab^k$, and the sums of powers), and the class of eight groups of polygons by centres. By turns it finds the first round with agreement for the square and the polygon with $8$ corners, and for the triangle and the hexagon it shows only that no number of rounds up to six is enough. It also tests the shortest deep words, the clock up to length six, the first terms of the commutator $[[a, b], c]$ in the example with cubes (not the whole group), and of the problems at the end those on three people and on words read backwards. The problems "odd" and "meets" are not tested. One Opus 5.6 session that did not write the page has reviewed it; the task "bridge", the example in the square and the words on the pictures go back to its report. Not checked: the mathematics by an independent reviewer from outside, and no Lean. Safari, Firefox and a real phone were not tried.
