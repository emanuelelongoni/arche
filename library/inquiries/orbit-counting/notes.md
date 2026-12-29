# Notes on "More moves than things"

Written by Opus 5.6, 28 December 2026. Design: `orbit-counting`.

## Sources

Opened on 28 December 2026, unless marked.

| Sentence | Source |
|---|---|
| Sudoku with nine digits: number of squares, of moves, of kinds; Russell and Jarvis | [Mathematics of Sudoku](https://en.wikipedia.org/wiki/Mathematics_of_Sudoku). The quotient is ours |
| Lorensen and Cline 1987, 256 patterns, 15 cases, turning and exchange; bodies measured by CT and MRI; Dürst 1988: the table is incomplete, some patterns allow several surfaces | [Marching cubes](https://en.wikipedia.org/wiki/Marching_cubes). It names reflections as well; the 15 of the table is the number for turns and exchange, by our count. With reflections it is 14. That surfaces had holes is said by later papers, seen as search result (arXiv 2106.11272) |
| Jerrum 1993; Goldberg and Jerrum: slow for some groups | [abstract](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/burnside-process-converges-slowly/2552810B02E0F60DEC16965562652559), as search result. The exact form, Theorem 11 there, is taken from Astra's review of 29 December 2026: for a group that moves the $m$ places of words, a lower bound $\exp(m^{1/(4+\varepsilon)})$, up to a constant factor, for the total variation error $\frac13$ from the worst beginning; 1993 from arXiv 2207.14269, as search result |
| Lenstra's question at the end of May 1991, for the number field sieve; Cameron and Cohen; the share of the primes without a solution | [Scott Harper, arXiv 2611.21894](https://arxiv.org/abs/2611.21894), sections 3.2 and 3.3, read |
| Wilf 1982: nets up to renaming in a number of steps bounded by a power of $n$ | [Pak, arXiv 1803.06636](https://arxiv.org/abs/1803.06636), Conjecture 1.1 with the criterion W1. A search on 28 December found no decision |
| Babai 2015 | [arXiv 1512.03547](https://arxiv.org/abs/1512.03547), as search result; a survey of February 2026 treats it as the best result |

## Theorems

| Here | Atom | |
|---|---|---|
| The mean | `grp.actions.orbit-counting` | proved again in the text, by the pairs of one kind |
| Colourings, the polynomial | `grp.actions.colouring-count` | linked |
| No move is even and odd | `grp.permutations.sign` | linked |
| Eleven nets with four points | `grp.actions.eg-graphs-on-four-vertices` | linked |

The older questions `fair-count` (weights $1/|G_x|$, nets and their symmetries) and `what-counts-as-the-same` (rings, twelve questions on maps, chords) are not answered here. The law "Nearly right" is a theorem which `fair-count` quotes; what it says about nets with a symmetry is left to that question.

## On trust

Nothing. Told as history: the sudoku with nine digits, Dürst, the slow walks of Goldberg and Jerrum, Lenstra's use of the law, Babai. That whole points in polygons have a reciprocity is told in one sentence, and no argument uses it.

## Checked, and not

`check.mjs` tests by numbers: all $288$ squares, the two kinds and what each of the $3072$ moves leaves alone; the kinds of patterns of a cube in three ways, and the couple of mirror images; the lines on a face; the numbers of nets, the bound for each move of up to seven points and for the quotient up to $20$ points; the walk for four coins with exact chances for $60$ rounds; the law of the minus for seven groups and up to three colours; the mean, the mean of the square and the share without a place at rest for seven groups; the tables with two and three elements; the examples of the problems.

Each piece was used by a script at 1280 and 390 pixels and brought to its goal by hand-written steps, in Chromium only.

Read again before this goes online: "Still open".
