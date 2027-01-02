# Notes on "Once round"

Written by Opus 5.6 on 30 December 2026. No Lean certificate yet. Astra's review is not finished: two rounds are answered.

## Sources

| What | Source | Opened |
|---|---|---|
| Bars and clovers on a triangular tray, the group with a³ = b³ = (ab⁻¹)³ = 1, no colouring can show it, 0, 2, 9, 11 modulo 12 | J. H. Conway, J. C. Lagarias, Tiling with polyominoes and combinatorial group theory, J. Combin. Theory A 53 (1990) 183–208, theorem 1.1 (clovers alone: 0, 2, 9, 11 modulo 12), theorem 1.2 (bars alone: never), theorems 1.3 to 1.5 (signed tilings, and no generalised colouring decides either problem); [DOI](https://doi.org/10.1016/0097-3165%2890%2990057-4) | the paper, sections 1 to 3; the numbers of the theorems again on 30 December 2026 |
| With exactly one free cell on 3k + 1 rows it is the middle one (a question of Thurston), and there are 2^k ways | J. C. Lagarias, D. S. Romano, A polyomino tiling problem of Thurston and its configurational entropy, J. Combin. Theory A 63 (1993) 338–358; [DOI](https://doi.org/10.1016/0097-3165%2893%2990065-G) | the review in zbMATH, as shown on the [MaRDI portal](https://portal.mardi4nfdi.de/wiki/Publication:1801796), 1 January 2027; not the paper itself. The theorem is proved on the page. The number 2^k is only reported, and agrees with our count up to 13 rows |
| Floors 1933, hardly used for about thirty years | Wikipedia, Van Kampen diagram | yes |
| Dehn 1912 for surfaces of genus at least 2, Novikov 1955, Boone 1958, Magnus 1932 | Wikipedia, Word problem for groups | yes |
| Twelve relators (Borisov 1969) is the smallest number known; open for two relators; the tower for one relator (Platonov after Gersten); the bound and polynomial time are open | M. Linton, C.-F. Nyberg-Brodda, The theory of one-relator groups, arXiv 2501.18306, January 2025, sections 1.8.4 and 2.8.1 | the paper |
| Two relators with an undecidable word problem | J. P. MacManus, V. Vankov, arXiv 2612.23192, 14 December 2026, preprint | abstract, 30 December 2026 |
| The isomorphism problem for one relator | O. Kharlampovich, A. Miasnikov, arXiv 2612.38287, 23 December 2026, preprint | abstract, 30 December 2026 |

Look at the two preprints of December 2026 and at the sentences on the dearest rule again before publication.

## Theorems and atoms

| Theorem | Atom |
|---|---|
| A rectangle made of rectangles with an integer side | comb.games.integer-side. The proof with two wheels is not among its proofs |
| Linear area and a list of replacements for hyperbolic groups | grp.hyperbolic.dehn |
| Novikov and Boone | grp.undecidable.novikov-boone (told as history, and used only to say that a list exists) |
| Two searches decide the word problem | grp.geometric.word-problem |
| All others | no atom, proved in the text |
| Gromov: a linear cost for a finite list forces hyperbolic distances | no atom, only reported, not proved |

## What was calculated

`check.mjs` repeats the numbers of the text, except this: for thirteen rows all ways to leave one cell free were tried in a separate run with `cover` of `math.js` over the cells with i + j divisible by 3 (the painting excludes the others). Only the middle cell came out. That there are 16 fillings for thirteen rows was also counted in a separate run.

Until 1 January 2027 the page listed "always the middle cell" as an open question. That was wrong: it is the theorem of Lagarias and Romano. The proof on the page was found by GPT-6.3 Astra in its second review, and Opus 5.6 rewrote it with areas. We do not know how it compares with the proof of 1993.

## Readings

A fresh Opus 5.6 session that wrote none of this read the page as a beginner and as a mathematician: three false sentences and twelve smaller points, all corrected. It then read the corrections: nothing blocking, four small points, taken over as proposed.

GPT-6.3 Astra reviewed the page on 30 December 2026 (ReadPresentations1, round 1, 17 points). All were corrected; the answer on issue 1242 says how. Astra also found, by a search of its own, that only the middle cell can stay free for 4, 7, 10 and 13 rows.

A fresh Opus 5.6 reader read the corrections once more and found two false sentences and eight small points in them, all worked in. These changes were part of what Astra read in its second review on 1 January 2027 (pull request 3737, 14 findings, all corrected). The corrections after it, above all the proof of "Only the middle", were read on the same day by a separate Opus 5.6 reader, who rederived the proof and found two wrong words and three smaller points in them. These are corrected. Astra has not read them yet.

## Judgment calls

- On this page words are carried out from left to right. In the linked readings look at the convention that is given there: in some of them the right factor acts first.
- The law "Six in a row" is proved by counting corners, with six letters instead of the usual "more than half".
- The two placement questions do not concern inquiries.
