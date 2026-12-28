# Notes on "Higher or lower"

Written by Opus 5.6, 28 December 2026.

## Sources

Opened on 28 December 2026.

| Sentence | Source |
|---|---|
| The game of Lena and Rolf, no list, sets on which Lena wins | [Baker 2006](https://arxiv.org/abs/math/0606253). Whole paper. It names Grossman and Turett (Mathematics Magazine 71, 1998) for the game |
| Walking along the line (known as real induction) | [Clark](https://arxiv.org/abs/1208.0973), who names Chao 1919 as the first. The wording with three rules is close to his |
| Dedekind 1872 | [Dedekind cut](https://en.wikipedia.org/wiki/Dedekind_cut). The original was not opened |
| Specker 1949 | [Specker sequence](https://en.wikipedia.org/wiki/Specker_sequence). The original was not opened |
| Turing 1936 | the table in the notes of the inquiry `one-argument` |
| Mahler 1968, the factor 3/2, still open | [arXiv 2510.11723](https://arxiv.org/abs/2510.11723) and the abstract of [arXiv 2411.03468](https://arxiv.org/abs/2411.03468) |
| Odd numbers equal to the sum of their smaller divisors, still open | [arXiv 2612.17714](https://arxiv.org/abs/2612.17714), abstract |

The players, the fence, the function that climbs, the wishes and the eight programs are told in our own way. Of none of them do we say that it is new.

## Theorems

These have an atom in the library.

| Here | Atom | Difference |
|---|---|---|
| The promise, and least upper bounds | `ana.line.supremum`, `ana.line.equivalent-forms` | The text proves the equivalence itself |
| Nobody is infinitely large, a fraction between any two | `ana.line.archimedean`, `ana.line.dense` | The text proves both |
| Two systems that keep the promise can be matched | `ana.line.unique` | Linked, not proved here |
| No list contains them all | `top.trace.interval-uncountable` | Another proof here, by the game |
| All alike | `logic.models.dense-orders` | The text proves it |
| No program decides which programs stop | `logic.diagonal.halting` | Linked, not proved here |

What no atom was found to hold is in `mathematics.yaml`.

## On trust

Nothing. The two open problems are told as open, with a source each.

## Sentences that date

Both parts of "Still open", and "nobody knows such a number" in the chapter "What a program can say".

## Checked, and not

`check.mjs` tests by exact fractions what the pieces and many sentences say. The pieces were used by a script and looked at in Chromium at 1280 and 390 pixels, at the beginning and at the end of each. Each claim in `mathematics.yaml` has a Lean certificate, written by Sonnet 5.6 (PR 3110, 28 December 2026), and Opus 5.6 compared each statement with its claim. Nobody has reviewed the text independently. Safari, Firefox and a real phone were not tried.
