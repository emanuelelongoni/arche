# Notes on "From here to there"

Written by Opus 5.6, 29 December 2026.

## Sources

Opened on 29 December 2026. The papers of Ringel, Mnëv, Richter-Gebert, Douady and Hubbard, and Grashof's book were not opened.

| Sentence | Source |
|---|---|
| Ringel's question of 1956; the thirteen points and their weights; for at most eight points, not all on one line, the pictures with one table are always in one piece; the smallest number was not known in 2013 | Tsukamoto, [New examples of oriented matroids with disconnected realization spaces](https://arxiv.org/abs/1201.2560), Discrete and Computational Geometry 49, 2013 |
| Mnëv 1988 | the same paper, introduction |
| The two friends and the two wagons | [Futility Closet, 6 January 2017](https://www.futilitycloset.com/2017/01/06/), after Tabachnikov, Geometry and Billiards, who names N. Konstantinov. There the rope and the radii are given with letters |
| The crossing from Brouwer's theorem | Maehara, [The Jordan curve theorem via the Brouwer fixed point theorem](https://webhomes.maths.ed.ac.uk/~v1ranick/jordan/maehara.pdf), American Mathematical Monthly 91, 1984, Lemma 2 |
| Chains can be straightened | Connelly, Demaine and Rote, Discrete and Computational Geometry 30, 2003. The page of the journal did not open; the sentence follows the summary in the paper on trees |
| Trees that cannot be brought into each other, exponentially many pieces | Biedl and others, [On reconfiguring tree linkages: trees can lock](https://arxiv.org/abs/cs/9910024), abstract |
| Four sticks as a circuit or two | Mauroy, Taslakian, Langerman and Jungers, [The four bars problem](https://arxiv.org/abs/1512.09177), opening pages. It supports the condition. The name of Franz Grashof is from general knowledge |
| The Mandelbrot set is in one piece (Douady, Hubbard) | [Mandelbrot set](https://en.wikipedia.org/wiki/Mandelbrot_set) |
| The announcements of December 2026 | [the page of the author](https://manvirjaswal.github.io/), with the date 20 December 2026, and [the entry with the state of the review](https://vibemathed.com/problem/mandelbrot-local-connectivity-conjecture), which gives 1984 for the question and 25 December for the proof checked by a computer. It says that this proof replaces one cited theorem by an argument of its own, and that on 27 December no independent mathematician had checked the argument |

**Look again before this goes online:** the paragraph on the Mandelbrot set, and whether an example with fewer than thirteen points is known. A repository on the web claims one with twelve points (seen on 29 December 2026, not confirmed), so the text says only what was known in 2012.

The proof of the condition for four sticks by the two doors, the task on the tangent and the problems on equal sticks, on forms and on nested sets were worked out for this text. None of them is claimed to be new. Lines in space that never meet and are never parallel were studied by Viro and Drobotukhina, Configurations of skew lines, 1989, see the survey [arXiv math/0611374](https://arxiv.org/abs/math/0611374), of which only the summary was seen. The product of three signs in the problem on three wires is presumably there.

## On trust

Nothing in the main line except Brouwer's theorem and the fundamental theorem of algebra, which are linked, and the theorem that sets described by polynomials have ways near each point. The section "The same table" uses it to conclude that there must be a difference if there is no way. The proof for the thirteen points gives the difference itself and does not use it. That there is no formula with radicals for the degree five is linked and not proved. The reports on few points, on Mnëv, on chains and trees and the section "Two further questions" are without proof, except for what is said there about the circle of the moth.

## Theorems

These atoms say something near to a claim of the text. Titles and statements were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| A function on an interval that is constant near each point is constant | `top.connected.intervals` |
| In one piece | `top.connected.in-one-piece`, `top.trace.connected` |
| Pieces that ways reach, open pieces | `top.connected.components` |
| Brouwer's theorem | `top.loops.brouwer` |
| The crossing | `top.second-proofs.crossing`, with the same proof |
| No value is left out | `top.trace.image` and `top.connected.intervals` together |
| The greatest value inside | `ana.potential.maximum`, `ana.pde.maximum` |

For the others no atom was found by a search through names and words. They stand in `mathematics.yaml`, with open certificates.

## Neighbours

"Exactly twice" asks what continuity forces and has the table, the climbers and the curve that fills a square; none of them is used here. The zero of a function appears here only as a wall that must be met. "Around nothing" and the texts on turning numbers count turns; here Brouwer's theorem is only used. The readings on spaces in one piece have the comb and the first definitions with open sets. Here the definition is the painting with two colours, and the path of the moth is another example than the comb.

## Reviewed

A fresh session of Opus 5.6, which did not write the text, read all of it on 29 December 2026 and calculated the four sticks, the fourteen rows and the thirteen points with its own programs. It found four faults: a wrong reason in a problem that has since been replaced, a missing case for the weights of the point 13, flat frames that were excluded too late, and a sentence on the news that said more than its source. All are corrected, and the same session read the corrections and the new parts again. The last changes of single sentences follow its second report. This does not replace the independent review by another model.

## Checked, and not

`check.mjs` tests by numbers: that the pulled triangle keeps its sense; the fourteen rows; for the four frames the lengths, the doors against the condition of the law, and that the hinges alone lead to the mirror image where it can be reached; for 222 more frames, those of 300 random ones that exist and are not nearly flat, only the doors against the condition; the pulled roots; that the friends can go and the wagons cannot, by a search over all pairs of places; for 60 000 choices of $s, t, u$ the points made with the ruler, the determinant of 9, 12 and 13, the formula for $s$ and that the table of the first picture occurs exactly in two separate regions; that the two pictures agree in all 286 entries. None of this proves the general statements.

A script brought every piece to its goal, or as near to it as can be, at 1100 and 390 pixels. Safari, Firefox and a real phone were not tried. No proof has a certificate.
