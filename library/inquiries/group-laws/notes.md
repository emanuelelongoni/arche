# Notes on "The fourth corner"

Written by Opus 5.6, 28 December 2026. Design: `group-laws`.

## Sources

Opened or searched on 28 December 2026.

| Sentence | Source |
|---|---|
| The rule of the corners is more than a century old | [Reconstruction of group multiplication tables by quadrangle criterion](https://arxiv.org/abs/math/0701697), found by **search**. The search results name Frolov 1890 and Brandt 1927, and disagree about who was first, so the text names nobody |
| Higman and Neumann 1952, one law for division | [McCune's page](https://cs.unm.edu/~mccune/projects/gtsax/), opened |
| Light's test; Rajagopalan and Schulman | [Light's associativity test](https://en.wikipedia.org/wiki/Light%27s_associativity_test), opened. Their paper (SIAM J. Comput. 2000) was not opened. The proof in the text is ours |
| Gowers and Long 2020, and the example | [abstract](https://arxiv.org/abs/1904.08732), opened. That Green proved it: announcements of Long's talks, **search** |
| Cayley 1854 | [Cayley's theorem](https://en.wikipedia.org/wiki/Cayley%27s_theorem), opened. He gave the correspondence without the word homomorphism |
| Higman 1951, the ring of four | the atom `grp.free.eg-higman-group-on-four-generators`, which says that the infinity is not proved there. The text tells it as history, and no argument needs it |
| Novikov 1955, Boone 1958 | `grp.undecidable.novikov-boone`; the years from memory |
| Eckmann and Hilton 1962 | [Eckmann–Hilton argument](https://en.wikipedia.org/wiki/Eckmann%E2%80%93Hilton_argument), opened |
| Ryser, Brualdi, Stein; Montgomery | [his paper](https://arxiv.org/abs/2310.19779) and the abstract of arXiv 2609.11006, which says that he proved $n - 1$ for all large $n$. Look again before this goes online |
| A group that shuffles cannot approach | [OpenAI's list](https://github.com/openai/math/blob/main/CONTENTS.md), number 197, preprint of 23 September 2026. Look again before this goes online |

## Theorems

| Here | Atom | |
|---|---|---|
| Once in each line | `grp.foundations.cayley-table-latin` | same |
| Two products are one | `top.interchange.laws`, `top.interchange.units-agree` | same, but the brackets are ours |
| Nothing is missing | `grp.free.residually-finite` | near; our statement is about words and shuffles of $n + 1$ cards |
| The rings of two and three rules, and finite groups | `grp.free.higman-two-generators-trivial`, `grp.free.higman-three-generators-trivial`, `grp.free.higman-relations-no-finite-quotients` | same; two and the finite case are proved in the text as well |
| The hairy ball | `top.loops.hairy-ball` | linked, used in try ball |
| Loops in a group | `top.loops.topological-group` | linked |

All other statements are in `mathematics.yaml`, without a certificate so far.

## Checked, and not

`check.mjs` tests by numbers: the torn table can be filled in with the two rules and not with the lines alone; all 36 places for $1$; the numbers of squares for four, five and six letters; division and the single law in both groups with six elements; the three tables of the test in the middle; the chance of $\frac18$ for all crowds; 3000 random words; the rings of two and three rules among the shuffles of four cards; the net; the problems. The chapter on shapes is argued and not calculated.

No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Nothing is taken on trust. That the ring of four is infinite is told as history.
