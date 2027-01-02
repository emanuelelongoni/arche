# Notes on "Two names for one place"

Written by Opus 5.6, 27 December 2026.

## Sources

Opened on 27 December 2026. They are articles of an encyclopaedia, and the original papers were not opened.

| Sentence | Source |
|---|---|
| Möbius and Listing 1858 | [Möbius strip](https://en.wikipedia.org/wiki/M%C3%B6bius_strip) |
| Tymoczko 2006, spaces of chords; two notes give a Möbius band; the space of lines | the same, and [Dmitri Tymoczko](https://en.wikipedia.org/wiki/Dmitri_Tymoczko) |
| Toeplitz 1911, smooth curves, the case still open, Vaughan about 1977, Greene and Lobb 2020 | [Inscribed square problem](https://en.wikipedia.org/wiki/Inscribed_square_problem) |
| The Klein bottle does not fit into space without crossing itself | [Klein bottle](https://en.wikipedia.org/wiki/Klein_bottle) |
| No method in four dimensions and more | [Classification of manifolds](https://en.wikipedia.org/wiki/Classification_of_manifolds) |

Vaughan's proof is reported there as ending with the projective plane: the band and a disc along the curve. The text ends with the band and its mirror image instead, because then nothing has to be known about the inside of the curve. That no such band stands over a table is proved for flat triangles here, and for any band in chapter 6 of "Around nothing" (`homology`).

## On trust

Still without a proof in the text or in the library:

1. In four dimensions and more no method decides whether two spaces are the same.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `top.surfaces.classification`.

That different numbers mean different surfaces is `top.surfaces.classification`. The text gives the idea with two nets and says what it lacks.

"The price of a turn" has the classification of surfaces glued from a polygon on trust. Here it is proved, with cuts and glue.

## Theorems

These atoms say something near to a claim of the text. The names and statements were looked at, and they were not compared word by word with the text. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| What a glued space is, by the maps out of it | `top.built.quotient`, `top.built.quotient-map` |
| How to recognise it | `top.built.recognise`, `top.built.eg-circle`, `top.built.eg-torus` |
| The moves on words | `top.surfaces.words`, `top.surfaces.moves` (with other forms of the same moves; those of the text are derived there) |
| Every word gives a ball, handles, or twists | `top.surfaces.normal-form`, `top.surfaces.classification` |
| Lists with conditions, and glue | `top.limits.pullback`, `top.limits.pushout`, `top.limits.attachment` |

The text says "continuous" for maps into spaces with distances only, and calls two spaces the same if they have the same places and the same continuous maps out of them. For the closed and bounded sets of the text this agrees with the open sets of the atoms. For the glued spaces of chapter 7 it is weaker, and nothing is claimed there about "the same" except that they are not the same as a set in a plane or in space.

No atom was found, by a search through names and words, for these: the space of chords of two and of three notes; no average on a circle; the rectangle on a curve; the frame of five rods; the half-line glued by fractions.

## Neighbours

"The price of a turn" counts corners, edges and faces of a glued cell, and gives handles and twists a price. Here it is proved that nothing else can occur. "Nothing between 0 and 1" has a problem on fifths and octaves. So the seventh chapter does not step round the circle by fifths but takes silence and all ratios of whole numbers.

## Checked, and not

`check.mjs` tests by numbers: the parts of the cut band; the two rules of the screen; the names of chords; that what the piece finds are rectangles, on twelve curves drawn by chance, and that it finds one on each; the three moves, the striking out and the loose letter on 3000 words drawn by chance (the number, the sidedness, and for the moves the word itself); all gluings of a square; for the frame the formula for the distance of C and E, the disc, and the place of D; the names of a note; the three names of a triad. A test by numbers proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. A script used every piece at 1100 and 390 pixels and measured that its height does not change. The button "Hear the chord" was pressed, but nobody has listened. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody has reviewed the mathematics independently.
