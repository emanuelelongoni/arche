# Notes on "Home again"

Written by Opus 5.6, 27 December 2026. Design: `walks`.

## Sources

Looked up on 27 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Pólya 1921; the fan; Rayleigh and musical instruments; $\frac16$ and $\frac13$ | [Doyle and Snell, Random walks and electric networks](https://arxiv.org/abs/math/0001057) | book, the passages used |
| Chance of a return in space $0.3405$ | [MathWorld](https://mathworld.wolfram.com/PolyasRandomWalkConstants.html) | page |
| Brooks, Smith, Stone, Tutte; the $33 \times 32$ rectangle; the electric current | [Tutte's account](https://www.squaring.net/history_theory/brooks_smith_stone_tutte_II.html) | page |
| Moroń published the rectangle in 1925 | [Compound perfect squared squares](https://arxiv.org/abs/1303.0599), and the year in Tutte's account | paper |
| Two walkers on the comb | [Krishnapur and Peres](https://arxiv.org/abs/math/0406487) | abstract |
| Walker who remembers: Davis 1990, the conjecture | [Kious, Schapira, Singh](https://arxiv.org/abs/1807.07167) | paper, introduction |
| The same in at least six dimensions, January 2026 | [Elboim and Kozma](https://arxiv.org/abs/2601.17972) | paper, introduction |
| Number of positions of the cube | [Rubik's Cube group](https://en.wikipedia.org/wiki/Rubik%27s_Cube_group) | page |

## Theorems

The conditions of each sentence were compared with the text of the atom on the branch `claude/inquiry-uniform-fibres`. The Lean certificates were not opened.

| In the text | Atom | Comparison |
|---|---|---|
| A fair walk surely comes home | `prob.walks.first-return` (b), `prob.finite.polya` (b) | the same; here from the equation for one step to the left, so another proof |
| The bent coin | `prob.walks.tilted` (a), (b) | the same |
| Home, and never home | `prob.finite.no-return` | the same; here by cutting and moving, there by reflection |
| Bounds for $a_n$ | `prob.walks.at-home` (b) | the atom is sharper, with $\pi$ |
| No mean time | `prob.walks.first-return` (c) | the same |
| The last tie | `prob.walks.last-zero` (a), (b) | the same |
| Once, on average; the mean time home | `x.prob.walks.one-visit` for the line, `prob.chains.kac` for finite chains | here one proof for all nets with the same number of streets everywhere, infinite ones too: no atom |
| The knight | `x.prob.chains.knight` | the same |
| The number of visits | `prob.walks.visits` | the atom is for groups, here for any net. The argument is the same |
| Town, three coins | `prob.walks.diagonal`, `prob.finite.polya` (b) | the same; $\frac5{13}$ here, $\frac25$ there |
| Two nails | `prob.walks.tree` with four neighbours | the same for the tree; that the string is the tree is argued in the text, no atom looked for beyond the clusters on walks |
| The least area | `prob.walks.escape` | the same |
| Closing streets | `prob.walks.fewer-streets` (b), `prob.walks.closed-streets` | the same |
| Lost in space | `prob.finite.polya` (c) | here with the bound $\frac16$, then $\frac13$, and another proof: no atom |
| Lost on the fan alone | no atom | |
| Two walkers | `x.prob.walks.two-walkers` | the same |
| A thousand floors, everywhere | no atom found | |

New for the library: cut and move, the mean time home in infinite nets, the bound from the fan. They need a certificate before anything goes online.

Quoted without proof as well: the chance $0.3405$, that a knight reaches every square, the number of positions of the cube, and what stands under "Still open".

## On trust

Still without a proof in the text or in the library:

1. The two walkers on the comb.

## Checked, and not

`check.mjs` goes through all walks up to 14 steps for cutting and moving, for the walks that never come home and for the last tie. It solves the equations for the visits in a round on rings, on a net with 25 places and on the chessboard, counts all ways in the town up to 12 steps and all words up to 9 letters, and tests the rectangle, the least area, the count of streets and 450 towns with streets closed by chance, on the code of the pieces. For the fan it tests that no street is used twice.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. Every piece was used by the shared script and by one of my own at both sizes, partly with the keyboard, and no height changed. Safari, Firefox and a real phone were not tried. No proof has been compared with a certificate, and nobody has reviewed the mathematics independently.
