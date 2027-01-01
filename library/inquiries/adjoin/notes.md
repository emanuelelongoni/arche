# Notes on "The price of a root"

Written by Opus 5.6, 29 December 2026.

## Sources

Opened on 29 December 2026. The original papers of Freiling and Rinne, Laczkovich and Szekeres, Laplace and Gauss were not opened.

| Sentence | Source |
|---|---|
| Freiling and Rinne 1994, Laczkovich and Szekeres 1995: which rectangles of one shape tile a square | [A summary](https://www.matem.unam.mx/~omar/notes/tiling.html) |
| Laplace 1795, and the gap that he assumed the roots to exist somewhere | [Fundamental theorem of algebra](https://en.wikipedia.org/wiki/Fundamental_theorem_of_algebra) |
| Comparing sums of square roots is open; the bound of 2023 | Eisenbrand, Haeberle and Singer, [arXiv 2312.02057](https://arxiv.org/abs/2312.02057), abstract |
| Artin and Schreier 1926 (characteristic 0) and 1927 (every field) | Keith Conrad, [The Artin–Schreier theorem](https://kconrad.math.uconn.edu/blurbs/galoistheory/artinschreier.pdf), Theorem 3.1 and the remark after its proof. Opened by the reviewer of this text |

The proof with the twin of $\sqrt2$ for sheets of paper is the usual one with a product of two additive functions, written here with the exchange of roots. The table of pairs with colours and the walk through the eleven parts are taken over from the readings of the inquiry. The count of numberings with one key was worked out for this text and is not claimed to be new.

## On trust

In the main line only the full price $120$ of $x^5 - x - 1$, which the linked atom proves. For $x^4 - x - 1$ the linked readings contain the tests by a cubic. The text gives the cubic, the price of its roots and the proof that the quartic is irreducible. The theorem of Artin and Schreier is only reported. The complete answer for all ratios of rectangles and the section "Still open" are reports without proof.

## Theorems

These atoms say something near to a claim of the text. They are on the branch `claude/inquiry-uniform-fibres`. Whether a certificate exists was not looked at for each.

| Claim | Atom |
|---|---|
| What one root brings | `fld.extensions.one-element` |
| Prices multiply | `fld.tower.degree` |
| All roots at once | `ring.splitting.field` |
| The full price for $x^5 - x - 1$ | `fld.equation.eg-all-permutations` |
| $x^4 + x^3 + x^2 + x + 1$ is irreducible | `ring.reduction.prime-sum` over the integers, `ring.content.transfer` for the step to $\mathbb{Q}$ |
| Numbers without a price; $\pi$ | `set.size.algebraic`, `nt.transc.values` |
| Rectangles cut into squares | `comb.tilings.squares` |
| Pieces on both sides | `fld.adjoin.reciprocity` |
| One key for two | `fld.galois.primitive` |
| Everything for two, by pairs | `fld.equation.symmetric` for the coefficients |
| All roots of all equations | `fld.adjoin.one-root-each` |
| One field for each finite number of elements | `fld.power.one-field` |

## Neighbours

The four readings of the inquiry have the same subject and other ways. "Numberings that obey" builds a ring of all roots; here the count comes from one key. "Three and three" proves the reciprocity with a tensor product read in two ways; here one colours a table of pairs. "One round" proves that one root for each polynomial is enough with finitely many subspaces that cannot fill a space, and uses ideals to make the field; here it is proved with one key and its twins. "One square root for all" (`dev.ana.complex.fundamental-algebra.unseen-roots`) and its atom `ana.complex.fundamental-algebra.proof-by-sums-of-roots` have the proof by pairs of roots, and the chapter "Everything for two" tells it again for degree 6, since the story needs it. The calculator, the rectangles, the nested roots, the cubes modulo a prime and the map of small numbers are in none of them. The proof for the sheets of paper is related to that of `comb.tilings.squares`. "Every drawing has a twin" uses the exchange of $\sqrt d$ and $-\sqrt d$ for drawings, and here it is used against sheets of paper.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used at both widths. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody outside this work has reviewed the mathematics.
