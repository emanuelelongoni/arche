# Notes on "No wrong turn"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source, and what was read |
|---|---|
| The pentagon of 1986 | the statement on the [page of Compfiles](https://dwrensha.github.io/compfiles/problems/Compfiles.Imo1986P3.html), opened. That the solution with heights is also known from Bernard Chazelle: search only, so the page does not say it |
| The game goes back to Mozes; Eriksson and others studied it with factors | Donnelly and Eriksson, [arXiv 0810.5371](https://arxiv.org/abs/0810.5371), abstract, introduction and list of references, opened. The classification of pictures is their Theorem 2.1 in a stronger form and for more general factors |
| Pancake flipping is NP-hard, 2011 | Bulteau, Fertin and Rusu, [arXiv 1111.0434](https://arxiv.org/abs/1111.0434), abstract, opened |
| Exact numbers up to 19; 22 turns for 19 | [OEIS A058986](https://oeis.org/A058986), opened |
| 5(n+1)/3 by Gates and Papadimitriou, 1979; 18/11 n; 15/14 n | "Pancake sorting" in Wikipedia, and the introduction of [arXiv 2612.29200](https://arxiv.org/abs/2612.29200), opened. Győri and Turán had the first bound independently |
| Preprints: 8/5 n; 4/3 n, December 2026; 13/12 n | the same preprint, abstract and introduction, opened. Look again before this goes online |
| Counting with many candidates by reflections | Grabiner, [arXiv math/0011218](https://arxiv.org/abs/math/0011218), introduction, opened. It names Gessel and Zeilberger, and Biane |

Nothing here is claimed to be new. Put together for this text: the sorting in the row, the staircase of the ring, the triangle with its three distances as the ring of three, the numbers that are pressed, the parabola as a mirror, and the pancakes as the case where the same kind of measure has a trap.

## The library

| Theorem | Entry |
|---|---|
| The pictures with weights | `grp.root-systems.extended`, with several lines between two places allowed. The page proves what it needs |
| The names A, D, E | `grp.root-systems.classification` |
| Votes for two candidates | `comb.count.ballot`, for "strictly ahead" |
| Walls, rooms and the game as a group | `grp.reflections.length`, `grp.reflections.matsumoto`, `grp.reflections.tits-cone`. The page does not use them |
| Longest common order, pancakes, the measure, the park | no entry found |

## Told as history, without a proof on the page

That pancake flipping is NP-hard, the bounds for many pancakes, the angles that belong to the arms, and the 120 mirrors in eight dimensions behind the arms 1, 2, 4. No argument in the main line leans on them.

## What was checked

`check.mjs` runs the pieces' own code: 2,000 random rows and 1,500 random rings. Each row and each ring with a positive sum is played in four random ways, and the number of presses is compared with the wrong pairs or families. For rows the pressed numbers are compared with the differences of heights. A ring whose sum is not positive is played once, up to 300 presses. It also tests the sixteen plays from three times −1; the place of the last 1; that each room of the park has a good door; the fall of the number of walls for 2,000 points and the formula with whole parts; 3k triangles up to k = 8; the presses of all arms in the piece; the heights in the pictures of row and ring for 400 single presses each; the six rooms and the six pictures with weights; all weights; the three solutions of the equation with fractions, with arms up to 59; 60 random starts for each of four arms; the hidden numbers, Q and the squares for the arms 1, 2, 4; all stacks up to six pancakes; all shelves with five books; the sixteen orders of votes by counting them.

Not checked by a computer: the general proofs. No certificate exists yet. The independent reviews by GPT-6.3 Astra and our answers are on pull request 3398.

## Who has read it

Two fresh sessions of Opus 5.6 that did not write it. One reviewed the mathematics and read the corrections again. The other read chapters 1, 3, 5 and 6 as a beginner, on pictures of the page.
