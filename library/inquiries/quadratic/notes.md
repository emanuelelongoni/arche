# Notes on "What the signs keep"

Written by Opus 5.6, 2 January 2027. This is a first draft: no second session has lifted it yet.

## Sources

| Sentence | Source |
|---|---|
| Arf on the note of ten lira | [Cahit Arf](https://en.wikipedia.org/wiki/Cahit_Arf), Wikipedia, read through a summary |
| Schiemann 1994, Milnor 1964, pairs in four letters | the survey [arXiv 2110.09457](https://arxiv.org/abs/2110.09457) and [arXiv 0910.2127](https://arxiv.org/abs/0910.2127), through a search; the survey was too large to open |
| Between n + 2 and 2 to the n squares, four for two letters, growth unknown | Becher and others, [arXiv 2302.11425](https://arxiv.org/abs/2302.11425), introduction opened |

From memory: that Sylvester gave the law of inertia its name; Schoenberg and Menger around 1930; distances in large molecules; Hermite in the middle of the nineteenth century; Pfister in the sixties; Conway's river; Artin 1927; the names Cassels, Ellison and Pfister for two letters stand also in the source above. Look at "Still open" again before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| Every form is a sum of squares with coefficients | `lin.forms.diagonal` | linked and used |
| The law of inertia | `lin.forms.inertia` | linked and used everywhere |
| No sum of squares for xy modulo 2 | `lin.forms.false-characteristic-two` | linked |
| A basis for an alternating product | `lin.forms.alternating` | linked and used |
| The two sisters | `geo.spacetime.eg-twins` | linked; the general inequality is proved here |
| Two and four squares, numbers that are not three | `nt.squares.brahmagupta`, `nt.squares.euler-four`, `nt.squares.not-three` | linked, the last one used |
| Formulas only for 1, 2, 4, 8 | `ring.clifford.hurwitz` | linked |

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers: the counting of signs; distances of random points in one to three dimensions; the clocks; Hermite's signs for random cubics; the vote for all parties of up to five guests and many of six; the two bases of four vectors modulo 2; the lowest place for many forms; the river for d = 2, 3, 7, 13; the signs in the first problem; all friends up to eight. This proves none of the general statements.

The pieces were opened in Chromium at 1280 and 390 pixels, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
