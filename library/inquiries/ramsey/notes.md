# Notes on "No draw"

Written by Opus 5.6, 27 December 2026. Design: `ramsey`.

## Sources

Looked up on 27 December 2026. Of the original papers only those marked "paper" were opened. Where the last column says "search", only a summary by the search engine was read, not the page.

| Sentence | Source | Read |
|---|---|---|
| Sim: Simmons 1969, no tie, the second player wins, found by computer in 1974 | [Sim](https://en.wikipedia.org/wiki/Sim_(game)) | page |
| Ramsey 1930, a question of logic | [Ramsey's theorem](https://en.wikipedia.org/wiki/Ramsey%27s_theorem), from the title "On a problem of formal logic" | page |
| $R(4,4) = 18$, Greenwood and Gleason 1955 | [MathWorld](https://mathworld.wolfram.com/RamseyNumber.html) | search |
| $43 \le R(5,5) \le 46$, 2024 | [Angeltveit and McKay](https://arxiv.org/abs/2409.15709) | search |
| Klein, Erdős, Szekeres, the name, $9$ and $17$, the conjecture | [Happy ending problem](https://en.wikipedia.org/wiki/Happy_ending_problem), [new bound of November 2026](https://arxiv.org/abs/2611.29344) | page, abstract |
| Schur used his theorem for Fermat's equation among remainders | [Lecture notes by Fox](https://www.cs.rit.edu/~spr/COURSES/CCOMP/foxram5.pdf); of [Schur's paper, 1917](https://eudml.org/doc/145475), only the entry | page |
| Van der Waerden 1927 | [Van der Waerden's theorem](https://en.wikipedia.org/wiki/Van_der_Waerden%27s_theorem) | search |
| Hales and Jewett 1963, "Regularity and positional games" | [Hales–Jewett theorem](https://en.wikipedia.org/wiki/Hales%E2%80%93Jewett_theorem) | page |
| No draw in four dimensions if only lines of words count (Hindman and Tressler) | [On Hales–Jewett and related numbers, 2026](https://arxiv.org/abs/2607.18111), which quotes their paper | paper |
| Rado 1933 | [Partition regularity for linear equations](https://sites.uml.edu/daniel-glasscock/files/2021/06/partition_regularity.pdf) | search |
| $R(k,k) \le (4-\varepsilon)^k$, 2023 | [Campos, Griffiths, Morris, Sahasrabudhe](https://arxiv.org/abs/2303.09521) | search |
| $x$, $x+y$, $xy$ in one list | [Moreira](https://arxiv.org/abs/1605.01469) | paper |
| $x$, $y$, $x+y$, $xy$ in one list of fractions; Hindman's question of 1979 for whole numbers | [Bowen and Sabok](https://arxiv.org/abs/2210.12290) | paper |
| Pythagorean triples: $7824$, $7825$, 200 terabytes; three colours open | the numbers: [Heule, Kullmann, Marek](https://www.cs.utexas.edu/~marijn/ptn/); what is open: [a survey by Frantzikinakis](https://arxiv.org/abs/2411.17523) | page; paper |
| Paris and Harrington 1977 | [Paris–Harrington theorem](https://en.wikipedia.org/wiki/Paris%E2%80%93Harrington_theorem) | page |
| Sums and products in one list, a preprint of September 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/paper.pdf), abstract read on 28 December 2026. The publisher lists no formal version. **This will date** | abstract |

Without a source: Hindman's name for the theorem on all sums (the library has the theorem as an atom).

## Theorems

The conditions of each sentence were compared with the text of the atom on the branch `claude/inquiry-uniform-fibres`. The Lean certificates were not opened.

| In the text | Atom | Comparison |
|---|---|---|
| Six points | `comb.ramsey.six` | the same |
| At least two triangles; the only draw with five points | no atom | |
| Ramsey's theorem for two colours, the binomial bound | `comb.disorder.recursion`, `comb.ramsey.graphs` | the atom has $s, t \ge 2$ and allows $R(1,t) = 1$; here $s, t \ge 3$ and the table begins at $2$ |
| $R(3,4) = 9$, $R(4,4) = 18$ | `comb.disorder.nine`, `comb.disorder.eighteen` | the same |
| Endless crowd | `comb.ramsey.infinite` | the same |
| From infinite to finite; groups of three | `comb.ramsey.hypergraph`, with 2 and 3 for $r$ | the same; here proved from the infinite theorem without König's lemma |
| A bounded sequence has a part that converges | `ana.line.bolzano-weierstrass` | the same; the atom has three other proofs. That every sequence has a part in one direction: no atom found |
| Convex polygons | `comb.ramsey.happy-ending` (b) | the same |
| Schur's theorem, the numbers $T_c$ | `comb.ramsey.schur`, `comb.disorder.many-colours` | the same |
| Fermat's equation and remainders | `comb.ramsey.fermat`; with the bound $T_n$ `comb.disorder.fields` | the atom says it for all finite fields; here only for primes |
| Nine numbers, 65 blocks | `comb.disorder.three-in-row`, `comb.disorder.three-blocks` | the same |
| Van der Waerden | `comb.ramsey.van-der-waerden` | the same |
| Hales and Jewett | `comb.ramsey.hales-jewett`, for two letters `comb.disorder.two-letters` | the same |
| Every figure | `comb.disorder.shapes` | the atom asks that $S$ is not empty; for the empty set there is nothing to show |
| The first player wins | `x.comb.disorder.noughts` (a problem) | the atom counts lines of words and $k \ge 3$; the proof here holds for both kinds of lines |
| Rado's theorem for one equation, both directions | no atom | |
| $R(k,k) > 2^{k/2}$ | `comb.ramsey.lower` | the same |
| A row with its step | `x.comb.disorder.steps` (a problem) | the same |
| Up or down | `x.comb.order.monotone` (a problem) | to be compared |
| Products, clubs | no atom found | |

New for the library: Rado's theorem for one equation, the count of mixed corners, clubs. They need a certificate before anything goes online.

Quoted without proof as well: the numbers for five of a kind and for pentagons and hexagons, who wins Sim, and what stands under "Still open".

## On trust

Still without a proof in the text or in the library:

1. What Paris and Harrington showed.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `comb.ramsey.hindman`.

That there is no draw in four dimensions is repeated in `check.mjs`.

## Checked, and not

`check.mjs` goes through all $2^{15}$ colourings of six points, all distances on a circle of eighteen, all $2^9$ colourings of nine numbers, the lists up to $13$, the three-colourings up to $27$, all full cubes, the primes below $400$ for cubes, and every equation that the piece allows. It also tests the walk through the crowd, convex polygons and the aiming blocks on the code of the pieces.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. Every piece was used by a script at both sizes, partly with the keyboard. Safari, Firefox and a real phone were not tried. No proof has been compared with a certificate, and nobody has reviewed the mathematics independently.
