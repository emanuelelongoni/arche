# Notes on "What the moves keep"

Written by Opus 5.6, 28 December 2026. One text for the two designs *sliding* and *lens*, named after the first.

## Sources

Looked up on 28 December 2026. "Read" says what was opened.

| Sentence | Source | Read |
|---|---|---|
| The craze of 1880, Loyd's claim and his thousand dollars, Johnson and Story 1879 | [15 puzzle](https://en.wikipedia.org/wiki/15_puzzle), after Slocum and Sonneveld | the article; not the book, not the two notes of 1879 |
| Wilson 1974 | the same article, and the entry `comb.nets.wilson` | not the paper |
| Tietze 1908, Alexander 1919, Reidemeister 1935 with the two classifications, $L(7,1)$ and $L(7,2)$ | [Mnev, Lecture notes on torsions](https://arxiv.org/abs/1406.3705), 1.1 and 6.4 | these sections |
| Brody 1960 | [Lens space](https://en.wikipedia.org/wiki/Lens_space) | the article |
| The game with two words, its state, the four words with four letters | [guest post of Lucas Fagan, 11 September 2026](https://terrytao.wordpress.com/2026/09/11/sair-competition-andrew-curtis-challenge/); still unknown in [a preprint of November 2026](https://arxiv.org/abs/2611.31420) | the post, the abstract |
| The announcement of June 2026 on the polynomial of Jones | [Carmi and Cohen](https://arxiv.org/abs/2606.22410) | the abstract |
| "A famous open problem", December 2026 | [Anghel, Baur, Schiffler](https://arxiv.org/abs/2612.22112) | the introduction |
| Andrews and Curtis 1965, Jones 1984 | [Andrews–Curtis conjecture](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture), [Jones polynomial](https://en.wikipedia.org/wiki/Jones_polynomial) | the articles |
| Between 152 and 205 | [God numbers for graphs, games and groups](https://arxiv.org/abs/2605.20243), May 2026 | the passage |

The catalogue of preprints at github.com/openai/math was searched on 28 December 2026 for the game with two words, the polynomial and the lens spaces: nothing on them. Look again before the text goes online.

## Theorems

The entries on nets and on lens spaces come with PR 2702 and have no certificate yet.

| Here | Entry | |
|---|---|---|
| Even or odd | `grp.permutations.sign` | the same fact; the proof with rings of arrows is in the text |
| Fourteen and fifteen, and the frame with $4 \times 4$ places | `comb.games.fifteen` | same |
| The last peg | `comb.games.solitaire` | same; ours finds the sums from the moves |
| What can be reached by sliding | `comb.nets.wilson` | same; one and two places are trivial and not in the entry |
| Rounds of three make every even arrangement | `grp.permutations.three-cycles-generate-an` | same |
| Ears | `comb.minors.ears` | same |
| Three ways between two places | `comb.nets.theta` | linked, not proved here |
| The net with seven places | `comb.nets.seven` | same |
| The six classes | `grp.linear.s6-outer-automorphism-from-pgl2-f5`, `grp.permutations.outer-automorphism-of-s6` | linked, not proved here |
| Cross-ratio | `geo.infinity.cross-ratio` | linked |
| Symmetric maps of the sphere | `top.lens.equivariant` | the entry has any linear $h$ with the determinant $1$ and $h^p = 1$ |
| Four facts on the degree | `top.degree.sphere` | same |
| $L(p, -q)$, $L(p, r)$ | `top.lens.same` | same |
| The loops | `top.lens.group` | same |
| Squares, and $L(5, 1)$, $L(5, 2)$ | `top.lens.square`, `top.lens.five` | the entries say it for homotopy equivalences |
| Colourings of knots | `top.knots.colouring`, `top.knots.trefoil` | same |

The proof for nets in the text is not that of the entry. It uses neither primitive groups nor Jordan's theorem, only the law on rounds that hang together. It covers the nets that begin with two rings with exactly one line in common; for the others the text links to `comb.nets.theta`.

## On trust

Nothing. Told as history, with the source in the text, and no argument leans on it: the classification of lens spaces by Reidemeister and Brody, that $L(7, 1)$ and $L(7, 2)$ are homotopy equivalent and different, and all under "Still open".

## Checked, and not

`check.mjs` tests by numbers: the rings of arrows on all arrangements of six things, the three positions of the frame, the sixteen patterns, both boards, the shown game and its other endings, all games on the triangle, the small frames and nets, the cube, the law on ears for all nets of up to seven places that it can make, the net with seven places with its fractions and cross-ratios, the numbers for the lens spaces, the knot, and the twists of the corners. Not tested by numbers: everything about continuous maps except the examples in the pieces.

No independent review and no certificate yet. The claims for certification are in `mathematics.yaml`.

The text is longer than the guide asks, about 13,700 words with a formula counted as one.
