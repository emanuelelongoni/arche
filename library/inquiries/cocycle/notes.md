# Notes on "The lost day"

Written by Opus 5.6, 2 January 2027. Design: `cocycle`.

Six of the seven readings of the design had not been written when this was written. The text stands without them and links only the one that exists.

## Sources

Opened on 2 January 2027, unless marked "search" or "memory".

| Sentence | Source |
|---|---|
| Pigafetta, 9 July 1522 | [R. H. van Gent, Utrecht](https://webspace.science.uu.nl/~gent0113/idl/idl_discovery.htm) |
| Samoa 2011; Verne's novel | memory |
| Hamilton and Graves 1843, Degen 1818, Hurwitz 1898 | memory; the theorem of Hurwitz is in the library |
| Ulam 1940, Hyers 1941; Baker, Lawrence, Zorzitto 1979 | memory |
| Numbers as rules | titles and authors of [A'Campo](https://arxiv.org/abs/math/0301015) and [Arthan](https://arxiv.org/abs/math/0405454); Schanuel: memory |
| Huygens 1665, Poincaré 1885 | memory |
| Brooks 1980, Culler 1981, Calegari, Duncan and Howie | memory; the last two also [Geometry Lab, Texas](https://sites.utexas.edu/geometry-lab/2024/11/28/our-work/) |
| Groups with 1024 and 2048 elements | search: Burrell 2022; [Groupprops](https://groupprops.subwiki.org/wiki/Groups_of_order_2048) |

**Look again before this goes online:** "Still open", both paragraphs.

## Theorems

| Here | Atom | |
|---|---|---|
| The equation (1), and the change by another choice | `grp.sections.cocycle`, `grp.sections.change` | proved again for the case that $A$ commutes with everything |
| Coprime numbers of elements | `grp.extensions.schur-zassenhaus-abelian-kernel` | linked, beyond the text |
| Only 1, 2, 4, 8 squares | `ring.clifford.hurwitz` | linked, no argument leans on it |
| The average speed, and that the start does not matter | `top.dynamics.rotation-number` | proved again |
| In step | `top.circle-maps.continuity` (a) | proved again |
| The interval for the speed 0 | `top.circle-maps.arnold` (e) | proved again |
| Clocks that commute | `top.circle-maps.commuting` (b) | proved again, try together |
| The rest | no atom found | `mathematics.yaml` |

History only, and no argument leans on it: Culler's exact number, that no average exists among the words, "Still open".

Told elsewhere and left out: carrying and its rarest form (`extensions-modules`, `small-groups`), the groups with eight elements (`small-groups`), adding extensions (`extensions-modules`), the belt (`coverings`).

## Checked, and not

`check.mjs` tests by brute force: the date line at every place, the bells for weeks of up to 39 days, all products of eight units, the calendar for 450 years, the root of two up to 400, both orders of two rules, clocks over 300 days and the two that stand still, all pairs of words with at most five letters, and the identity with $[a,b]^3$.

The curve of speeds in the piece is calculated from 400 days, so its steps are rounded a little.

No certificate, no independent review. Chromium only.
