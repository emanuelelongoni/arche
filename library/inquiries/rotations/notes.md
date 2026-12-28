# Notes on "The price of a turn"

Written by Opus 5.6, 27 December 2026.

## Sources

Opened on 27 December 2026. They are surveys and articles of an encyclopaedia, and the original papers were not opened.

| Sentence | Source |
|---|---|
| Fedorov 1891, Pólya 1924 | [Wallpaper group](https://en.wikipedia.org/wiki/Wallpaper_group) |
| Thurston's folded paper, Conway's Magic Theorem | [Orbifold notation](https://en.wikipedia.org/wiki/Orbifold_notation) |
| Shechtman 1982 | [Quasicrystal](https://en.wikipedia.org/wiki/Quasicrystal) |
| Hurwitz 1893, genus 3 with 168 motions | [Hurwitz's automorphisms theorem](https://en.wikipedia.org/wiki/Hurwitz%27s_automorphisms_theorem) |
| The surface with 168 motions has 24 heptagons | [Klein quartic](https://en.wikipedia.org/wiki/Klein_quartic) |
| 17, 219, 4783 kinds, and more than 28 million in dimension 6 | [Space group](https://en.wikipedia.org/wiki/Space_group) |
| Bourgain and Gamburd 2007, and the open case | [Spectral gap conjecture](https://en.wikipedia.org/wiki/Spectral_gap_conjecture) |

## On trust

Still without a proof in the text or in the library:

1. Two patterns are of the same kind exactly if they have the same bill.
2. There are finitely many kinds of patterns in each dimension.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `geo.hyperbolic.half-plane`, `geo.hyperbolic.area`, `geo.hyperbolic.angles`, `geo.tilings.poincare`.

Told as history, with the source in the text, and no argument leans on it: Bourgain and Gamburd 2007; the counts of kinds, for six dimensions Plesken and Schulz 2000 ([Space group](https://en.wikipedia.org/wiki/Space_group)).

## Theorems

These atoms say something near to a claim of the text. The statements were opened, and they were not compared word by word with the text. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| Only the orders 2, 3, 4, 6 | `grp.reflections.crystal`, `grp.linear.crystallographic-restriction` (both for a rotation that keeps a lattice; the text starts from a tidy group with two centres) |
| The price on a ball and its solutions | `grp.linear.pole-counting-equation` |
| All tidy groups of a ball | `grp.linear.finite-subgroups-of-so3`, `grp.linear.rotation-groups-of-the-solids` |
| Angles of a triangle on a ball | `geo.surfaces.girard` |
| 720° missing | `geo.surfaces.polyhedra` |
| Triangles for each triple | `geo.tilings.triangle`, `geo.tilings.spherical` (would remove a part of number 3 above) |
| Seventeen | `grp.crystal.bieberbach`. The count itself is stated in the library without a proof, and the text says "On trust" |
| At most 84(g − 1) | `top.surfaces.symmetries` (for maps made of darts; the text takes a surface with a net) |
| 24 heptagons with 168 motions | `top.surfaces.klein-map` |

No atom was found, by a search through names and words, for these: the law of two pins; the budget 2 by gluing a cell; the four distances for two thirds; the twelve poles from 5h² = 1; the half price of a corner; the pattern of order 10 with its twins; the open end of a ribbon; the price 1 − k/6 of a face.

## Neighbours

"Nothing between 0 and 1" proves with a shrinking pentagon which regular polygons fit into a lattice. Here the start is another one: two centres and no lattice. The shift has to be found first, and the shortest arrow then leads to the law of two pins. "The sum of its parts" proves modulo 5 that two turns of a ball obey no rule. So that proof is not told here.

## Checked, and not

`check.mjs` tests by numbers what the pieces show and many claims of the text: the pairs of pins from 2 to 8, the pole counts, all solutions up to N = 120, the law of the third turn, the four distances, the twelve points, the seventeen bills by a search through all ways to spend 2, the centres, corners and mirrors of each of the seventeen pictures, the cheapest triple, the twins, and the price of faces. A test by numbers proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. A script used every piece at 1100 and 390 pixels, and bought all seventeen patterns. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody has reviewed the mathematics independently.
