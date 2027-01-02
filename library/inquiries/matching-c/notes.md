# Notes on "Nobody left over"

Written by Opus 5.6, 27 December 2026.

## Sources

Looked up on 27 December 2026. The originals were not opened.

| Sentence | Source |
|---|---|
| Max Black, 1946, the board without two corners; Gomory's proof | [Mutilated chessboard problem](https://en.wikipedia.org/wiki/Mutilated_chessboard_problem) |
| König 1931, Hall 1935, Petersen 1891, Tutte 1947 (by algebra) | [Plummer, Matching theory, a sampler](https://web.eecs.umich.edu/~pettie/matching/Plummer-matching-theory-survey.pdf) |
| The trick with 124 cards, and a rule for it | [Kleber, The best card trick](https://classes.csail.mit.edu/6.042/spring18/Kleber-cardTrick.pdf) |
| Karp 1972, three sides | [3-dimensional matching](https://en.wikipedia.org/wiki/3-dimensional_matching) |
| Ryser's conjecture, 1967 | [Montgomery](https://arxiv.org/abs/2310.19779) |
| The conjecture of Berge and Fulkerson | [Open Problem Garden](https://openproblemgarden.org/op/the_berge_fulkerson_conjecture) (search extract only, the page did not open) |

Whether either conjecture has been settled very recently was not found out with certainty. The text says "we know of no proof".

## Theorems

Atoms on the branch `claude/inquiry-uniform-fibres`. The statements were laid beside the text. Whether each has a certificate was not looked up.

| Here | Atom | Difference |
|---|---|---|
| Hall | `comb.order.hall` | here the lists may be infinite, as long as there are finitely many people |
| two cuttings | `comb.pairs.equal-pieces` | none |
| at least d, at most d; Latin squares | `comb.order.regular` | here only an inequality on each side, and one side is served |
| cosets | `comb.order.common-representatives` | here only finite groups |
| König; the burnt block | `comb.order.konig`, `comb.pairs.zero-block` | other words |
| few zeros | `comb.algebraic.few-zeros` | here for a field with p elements |
| Dilworth | `comb.order.dilworth` | none |
| the coin | `comb.pairs.coin-game` | the players are called I and you |
| Berge, Tutte, Petersen | `comb.matchings.berge`, `.tutte`, `.petersen` | none |
| closed surfaces | `comb.pairs.triangles` | none |
| both sides; Cantor, Schröder, Bernstein | `comb.pairs.both-sides` | here all of A and all of B |
| endless crowds with finite lists | `comb.order.hall-infinite` | here only for countably many people |

No atom was looked for: the sheet with pins, the timetable (`geo.convex.birkhoff` is near), one side with two candidates each, at most one matching in a tree, and three of the four closing problems (tournament, trick, subsets). The fourth is `x.comb.pairs.trees`.

## On trust

Still without a proof in the text or in the library:

1. The question with three sides belongs to the NP-complete problems.

## Checked, and not

`check.mjs` tests by numbers: Hall and König against all groups on 300 small examples, all 1,024 boards with one white and one black square burnt, the round trip, the third board, the timetable, the cosets, rooks on the board with 100 rows, ten people in a row, the coin on small boards by trying everything, two matchings laid over each other, Tutte's condition on 400 small crowds, the solid, the trick with three cards, and tournaments.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and all nine pieces were used by a script at both sizes. Nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
