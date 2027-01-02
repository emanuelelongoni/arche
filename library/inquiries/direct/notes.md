# Notes on "Two at once"

Written by Opus 5.6, 2 January 2027. Design: `direct`.

## Sources

Opened on 2 January 2027, unless marked "search" or "memory".

| Sentence | Source |
|---|---|
| Goursat 1889 | the reading `dev.grp.products.goursat.matching-quotients` and its atom |
| Turns in four dimensions, simple groups in the others | [Wikipedia](https://en.wikipedia.org/wiki/Rotations_in_4-dimensional_Euclidean_space) |
| Whitehead 1935, and the product with a line | [Wikipedia](https://en.wikipedia.org/wiki/Whitehead_manifold) |
| Cancellation problem, $n = 1$ and $2$ | memory: Abhyankar, Eakin, Heinzer 1972; Fujita 1979, Miyanishi and Sugie 1980 |
| The example for $n = 4$ | [OpenAI's list, 047](https://github.com/openai/math/blob/main/CONTENTS.md), 23 September 2026, with Lean files |
| $n = 3$ open | search: arXiv 2603.10181, 2603.04167 |
| Wiegold, small Ree groups | [arXiv 2510.06479](https://arxiv.org/abs/2510.06479), abstract; the rest from a search (arXiv 1109.0155) |

**Look again before this goes online:** "Still open", both paragraphs.

## Theorems

| Here | Atom | |
|---|---|---|
| The 60 even orders are simple | `grp.permutations.a5-simple` | used |
| Normal subgroups for five and four discs | `grp.permutations.normal-subgroups-of-sn`, `.normal-subgroups-of-s4` | used |
| Odd and even | `grp.linear.odd-orthogonal-groups-split` | same statement |
| A turn of space has an axis | `grp.linear.euler-rotation-theorem` | used |
| Quaternions, and turns of space by them | `geo.quaternions.algebra`, `geo.quaternions.rotation` | used for the law on four dimensions |
| Shared quotients in general | `grp.products.goursat` | told in the reading, not proved here |
| The rest | no atom found | `mathematics.yaml` |

History only, and no argument leans on it: the simple groups of turns in other dimensions, Whitehead's space, "Still open".

Told elsewhere and left out: how many plates two buttons can control (`aut`, nineteen), cancelling by counting maps (`arrows-first`), the example $\mathbb Z/11 \rtimes \mathbb Z$ (the reading on cancellation).

## Checked, and not

`check.mjs` tests by brute force: the three wirings, the sizes 576, 96, 24 and that two buttons never give 288, the sorted tables, which dice have independent questions, the top card for $n \le 5$, the three plates, the 24 and 48 positions of the sign, which polygons up to 12 corners split, the knobs on quaternions, and the rims for up to four straps.

Not tested by a program: the two thick cloths and the real paper band. Their proofs are by pictures in words.

No certificate, no independent review. Chromium only.
