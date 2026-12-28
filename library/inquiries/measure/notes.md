# Notes on "The sum of its parts"

Written by Opus 5.6, 27 December 2026.

## Sources

All opened on 27 December 2026. Except for the last three rows, the originals were not opened.

| Sentence | Source |
|---|---|
| The square of 64 and 65, Schlömilch 1868 | [Chessboard paradox](https://en.wikipedia.org/wiki/Chessboard_paradox) |
| Wallace, Bolyai, Gerwien; Dehn around 1900 | [Wallace–Bolyai–Gerwien theorem](https://en.wikipedia.org/wiki/Wallace%E2%80%93Bolyai%E2%80%93Gerwien_theorem) |
| Blichfeldt 1914, in a more general form | [Blichfeldt's theorem](https://en.wikipedia.org/wiki/Blichfeldt%27s_theorem) |
| Minkowski, and the geometry of numbers | [Minkowski's theorem](https://en.wikipedia.org/wiki/Minkowski%27s_theorem) |
| Vitali 1905 | [Vitali set](https://en.wikipedia.org/wiki/Vitali_set) |
| Solovay 1970, with an inaccessible cardinal | [Solovay model](https://en.wikipedia.org/wiki/Solovay_model) |
| Banach 1923, a size for all sets in the plane | [Banach measure](https://en.wikipedia.org/wiki/Banach_measure) |
| Hausdorff 1914 | [Hausdorff paradox](https://en.wikipedia.org/wiki/Hausdorff_paradox) |
| Banach and Tarski 1924; Robinson 1947, five parts and not four | [Banach–Tarski paradox](https://en.wikipedia.org/wiki/Banach%E2%80%93Tarski_paradox) |
| Tarski 1925, Laczkovich 1990 | [Tarski's circle-squaring problem](https://en.wikipedia.org/wiki/Tarski%27s_circle-squaring_problem) |
| Not with scissors; by shifts alone; measurable parts, 2017 | [Grabowski, Máthé and Pikhurko](https://arxiv.org/abs/1501.06122) |
| Erdős 1974, "I hope there are no such sets"; $2^{-n}$ was open in 2024 | [Survey after 50 years](https://arxiv.org/abs/2412.11062) |
| $0.2267$, Croft 1967 with $0.22936$, the bound $0.2470$, Erdős on a quarter | [Ambrus and others](https://arxiv.org/abs/2207.14179) |
| The pattern $2^{-n}$, a preprint of September 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/The-dyadic-case-of-the-Erdos-similarity-conjecture-September-25-2026/paper.pdf) (abstract), [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/084.md), [an independent run](https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/DyadicAvoidance.log), read on 28 December 2026. Checked by us too: `library/evidence/outside-lean/DyadicAvoidance.lean` |

## Theorems

These atoms are the nearest in the library. Each has still to be compared with the sentence here.

| Here | Atom | What differs |
|---|---|---|
| Every polygon is a rectangle | `geo.rigidity.bolyai-gerwien` | our proof lays two pavings with the same shifts on each other |
| Dehn, stated only | `geo.polytopes.dehn` | |
| Turning, pushing and stretching | `ana.lebesgue.linear` | theirs for Borel sets and every matrix, ours for figures with a thin border |
| Overlap, and a symmetric convex figure | `geo.lattice.blichfeldt`, `nt.squares.minkowski` | ours in the plane, bounded, with a thin border |
| The price | `ana.lebesgue.existence` | ours on the line |
| The points of a stick are not a row | `top.trace.interval-uncountable` | ours by the price |
| The dust | `ana.length.dust` | |
| Nearly drawn sets, one cut | `ana.lebesgue.caratheodory`, `ana.length.open-outside` | they cut every set, or use open sets; ours is approximation by finitely many arcs on the circle |
| Vitali | `set.size.vitali` | theirs on the line, ours on the circle |
| Every small distance | `ana.measure.steinhaus` | ours on the circle, and with three points |
| Close to a fraction | `nt.approx.dirichlet` | theirs with the bound $\frac1{N+1}$, ours with $\frac1N$ |
| Two turns without a rule | `grp.amenable.rotations` | the same two matrices |
| Doubling | `grp.amenable.free-action`, `grp.amenable.equidecomposable`, `grp.amenable.banach-tarski` | |

Without an atom, as far as a search by name shows: size by counting dots, with turning settled by a disc; that one cut is enough; that the circle cannot be doubled, by $2^n > (n+1)^k$; the two squares by a disc; the octagon; the whole side; that the numbers close to fractions up to $\frac1{q^3}$ cost nothing.

## Left out of the design

Dimension, and the uniqueness of the measure. The chapters on the circle and the sphere took their place, because they answer the question.

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `grp.amenable.solvable`.

Told as history, with the source in the text, and no argument leans on it: Solovay 1970; Banach 1923, a size for all sets in the plane ([Banach measure](https://en.wikipedia.org/wiki/Banach_measure)); Laczkovich 1990; Ambrus and others.

Told as news or knowledge from outside, without the mark: Erdős's question on patterns.

New in the text on 28 December 2026: that a disc in the plane cannot be doubled, by counting with a finite collection of motions from `grp.amenable.solvable`.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. All eight pieces were used by a script at 1100 and 390 pixels, and their height stays the same up to one pixel. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
