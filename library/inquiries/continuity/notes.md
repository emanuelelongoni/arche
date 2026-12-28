# Notes on "Exactly twice"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| Turning a table on the spot, 35°, legs long enough | [arXiv math/0511490](https://arxiv.org/abs/math/0511490), as a search gave its main result |
| Two climbers: Homma 1952, the number of turns can grow with the square | [Mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem), found by a search |
| Sharkovskii 1964, the order, both directions, Li and Yorke 1975 | [Sharkovskii's theorem](https://en.wikipedia.org/wiki/Sharkovskii%27s_theorem) |
| Dyer 1954, Boyce and Huneke 1967 | [Common fixed point problem](https://en.wikipedia.org/wiki/Common_fixed_point_problem) |
| Inscribed squares: open in general, which curves are settled, Greene and Lobb | [Inscribed square problem](https://en.wikipedia.org/wiki/Inscribed_square_problem), last edited in November 2026 |
| Billiards in triangles | [Triangular billiards](https://en.wikipedia.org/wiki/Triangular_billiards) |
| A closed path in every polygon | [arXiv 2606.10102](https://arxiv.org/abs/2606.10102), abstract only, one version, of June 2026. No independent judgement was found, so the text calls it a preprint |
| Peano 1890, Hilbert a year later, Toeplitz 1911 | Common knowledge, no source opened |

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| No height is skipped | `ana.cont.intermediate` | Proved again, in a few lines |
| The best one is there | `ana.cont.extreme`, `top.trace.extrema` | Proved again for an interval |
| One tolerance for all | `ana.cont.uniform`, `top.compact.heine-cantor` | Proved again, with three halves |
| Three forces everything | `top.dynamics.period-three`, `top.dynamics.false-circle` | Proved again |
| Only the lengths 1/n are certain | `ana.cont.universal-chord` | Linked |
| Two pancakes, a necklace with many kinds | `top.loops.ham-sandwich`, `geo.discrete.necklace` | Linked |
| A curve that fills a square | `top.compact.peano-curve` | Built here in Hilbert's way |
| Skipping no height is not enough | `ana.cont.false-converse` | Linked, and a second example is proved |

What no atom was found to hold is in `mathematics.yaml`.

## On trust

Nothing. Sharkovskii's order, the real table that tilts and the two commuting functions are told as history with a source, and no argument uses them.

## Sentences that date

"Still open": both entries.

## Checked, and not

`check.mjs` recalculates the numbers of the pieces. It also tries all zigzags with up to six corners on five heights against the first theorem, finds the closed walk of the climbers, and counts the numbers that come back after three steps in the example with the period five. The proofs were read again by their writer. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently.

The table is a model: four points above the corners of a level square. The text says so after the first task.
