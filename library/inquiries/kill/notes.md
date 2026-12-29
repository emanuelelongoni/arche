# Notes on "Seven pennies"

Written by Opus 5.6, 28 December 2026. Design `kill`.

One idea carries the text: what follows from equations is proved by factors, and what does not follow is shown by a world. Error-correcting codes, clocks, the number $i$ and numbers with the square $0$ are in the treatise on zero and are not told again. The readings on quotients are linked.

## Sources

Opened on 28 December 2026. The papers of Blass, Buchberger, Post, Markov, Rabinowitsch, de Bruijn and Erdős themselves were not opened.

| Sentence | Source |
|---|---|
| The game with pennies, 2007 | [Dan Piponi](https://blog.sigfpe.com/2007/09/arboreal-isomorphisms-from-nuclear.html); four moves with negative pennies are in a comment there |
| Blass, "Seven trees in one"; the friend is not needed (2002) | [Fiore and Leinster](https://arxiv.org/abs/math/0212377), the paper itself |
| De Bruijn's son and the bricks | [De Bruijn's theorem](https://en.wikipedia.org/wiki/De_Bruijn%27s_theorem) |
| Conway's soldiers, 2, 4, 8 and 20 pegs | [Conway's Soldiers](https://en.wikipedia.org/wiki/Conway%27s_Soldiers) |
| De Bruijn and Erdős 1951 | [De Bruijn–Erdős theorem](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory)) |
| Buchberger's thesis of 1965 | [Gröbner basis](https://en.wikipedia.org/wiki/Gr%C3%B6bner_basis) |
| Small change as an example for it | known; a similar one is in [arXiv math/0310194](https://arxiv.org/abs/math/0310194) |
| Post and Markov 1947 | [Word problem](https://en.wikipedia.org/wiki/Word_problem_(mathematics)) |
| Rabinowitsch 1929 | [Rabinowitsch trick](https://en.wikipedia.org/wiki/Rabinowitsch_trick) |
| The curve $(s^4, s^3t, st^3, t^4)$: yes for $p = 0$, open for complex numbers in 2005 | [Barile, arXiv math/0511291](https://arxiv.org/abs/math/0511291), the introduction |

**This will date:** "Still open". One search on 28 December 2026 found no answer, and the list of preprints of github.com/openai/math has none either. Look again before the text goes online.

## Theorems and entries

| Here | Entry | Difference |
|---|---|---|
| Bars in a box | `comb.games.bars` | here with an argument that also excludes negative bars |
| No soldier in the fifth row | `comb.games.soldiers` | the same |
| The last peg | `comb.games.solitaire` | the same five holes |
| A field in which nothing has gone wrong | `ring.maximal.above` | linked for the step without end |
| Colouring without end | `logic.models.colouring` | the same theorem, here by equations |
| When all quarrels are settled; the search ends | `ring.groebner.buchberger`, `ring.groebner.algorithm` | linked; the coins are proved here |
| Complex numbers are enough | `ring.comm.weak-nullstellensatz` | linked |

The game with pennies, the three colours as equations and the table with the square $0$ have no entry that we found.

## On trust

Nothing. The theorem of Fiore and Leinster, the numbers of soldiers for the rows 1 to 4, and the theorem of Post and Markov are told with who, when and source, and no argument leans on them.

## Checked, and not

`check.mjs` tests: that 18 is the smallest number of moves (all positions with at most 10 pennies, which 18 moves cannot exceed), the balance, the way with a friend's penny, the number of colourings of the four nets, both systems of coins against a search for the fewest coins, the tables on eight clocks, the weights of the path, and what the pieces say. The pieces were used by a script at 1280 and 390 pixels and looked at. Nobody has reviewed the mathematics independently, and no claim has a certificate. Safari, Firefox and a real phone were not tried.
