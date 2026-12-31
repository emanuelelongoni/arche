# Notes on "Look-alikes"

Written by Opus 5.6 in the night from 29 to 30 December 2026.

The question of the design is "How do the fields in between match the subgroups?" The page asks what lies behind it: what can be known when some things look alike. The question of the design is answered in the chapters "Forced likeness" and "Nothing is lost".

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| Messiaen's modes of limited transposition; the second one comes back after three steps | [Mode of limited transposition](https://en.wikipedia.org/wiki/Mode_of_limited_transposition) |
| Shafarevich and the solvable groups; the general question is open; every sporadic simple group occurs | [Inverse Galois problem](https://en.wikipedia.org/wiki/Inverse_Galois_problem) |
| $M_{23}$, August 2026, six authors, a polynomial of degree 23 with rational coefficients | [arXiv 2608.08538](https://arxiv.org/abs/2608.08538), the page with the abstract; version 1 of 9 August, version 2 of 7 October 2026. The paper itself was not read. Look again before release |

The proof of the main theorem is put together here from known parts: subalgebras of a finite power of a field are given by partitions, and the independence of pictures is Artin's argument with the shortest relation. In the language of the books it is descent along the isomorphism of $L \otimes_K L$ with the maps $G \to L$. The atom `fld.descent.split-algebras` states Grothendieck's general form.

## On trust

Nothing in the main line. Reported without proof: the groups that occur over the rational numbers, the theorem of Stone and Weierstrass (linked), the correspondence for infinite extensions (linked: `fld.infinite-galois.krull`, and an example in `fld.infinite-galois.false-index`), all 24 permutations for $x^4 + 8x - 12$ (linked), all 120 for $x^5 - x - 1$ (linked), one element for finite fields (linked).

## Theorems

These atoms say something near to a claim of the text. Whether a certificate exists was not looked at for each.

| Claim | Atom |
|---|---|
| As many dimensions as places | `fld.galois.artin` |
| The fields in between | `fld.galois.correspondence` |
| No equation between automorphisms | `fld.galois.independence` |
| Two observers, for fields | `fld.between.meet-join` |
| Worlds of continuous functions | `top.compact.stone-weierstrass` |
| Finitely many subspaces do not cover | `lin.dimension.union` |

## Neighbours

The readings of the inquiry prove the correspondence with the shortest solution of a system of equations and with a row of inequalities, and show ten fields, copies of fields, square roots in polygons, and closed groups. The page proves the correspondence in another way, from the law on worlds, and tells none of these examples again. "What do coverings, field extensions and actions have in common?" (`dev.top.coverings.equivalence.two-lists`) has the parallel to coverings, so the page leaves it out. The page "The price of a root" uses $\sqrt2 + \sqrt3$; here it is $\sqrt2 + \sqrt5$. Lamps, chords, shared knowledge, roots as places for solving in two steps, and the step from five lamps to Stone and Weierstrass are in no other text that was found.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text (the ten sums only by numbers, their proof is in "Try tensums"), counts all worlds modulo 2 and 3 on three places by force, all partitions that the four groups respect, and the 76 chords. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used at both widths and brought to its goal once. One Opus 5.6 session that did not write the page has reviewed it; the sections "From the other side" and "A helper from outside" go back to its report. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody outside this work has reviewed the mathematics.
