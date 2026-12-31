# Notes on "What a group remembers"

Written by Opus 5.6, 29 December 2026.

## Sources

Opened on 29 December 2026.

| Sentence | Source, and what was read |
|---|---|
| Bachmann's book, geometry from a group with reflections | A survey of ring geometry, [arXiv 2003.02881](https://arxiv.org/abs/2003.02881), the section on the school of Bachmann. It describes the second edition. The book was not opened, and the text gives no year |
| Comparing tables in about $n^{\log_2 n}$ steps; a smaller exponent since; Sun 2023 | Sun, [arXiv 2303.15412](https://arxiv.org/abs/2303.15412), abstract and introduction: the class ($p$-groups of class 2 and exponent $p$) "has been identified as a major barrier", and the new time is $n^{O((\log n)^{5/6})}$. That the question is still open in 2026: a search found only papers on special classes |
| Neukirch and Uchida | Saïdi and Tamagawa, [arXiv 1909.08829](https://arxiv.org/abs/1909.08829), introduction. The theorem is stated for isomorphisms of profinite groups. That is why the text says that one must also be told which elements are near each other |
| The section conjecture | Bresciani, [Journal de théorie des nombres de Bordeaux 38 (2026)](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1362/), abstract: it is proved for some curves only |

That the reflections and half turns carry the geometry of the plane is well known. The proof by "between" that only the size is lost, the way from one right angle to sum and product for the ball, and the choice of examples were worked out for this text. None of them is claimed to be new.

## On trust

In the main line two things are used and named. One is Eisenstein's criterion, for the equation $z^4 = 5z^2 - 5$. The other is that every independent set of real numbers over the fractions lies in one to which no further number can be added (the axiom of choice). "Still open" reports without proof. That seven and nine corners behave like five is said without proof, and so marked. That a one-to-one map of the paper onto itself that carries every line onto a line is affine up to a renaming of the numbers is proved in the reading that is linked there.

## Neighbours

The five finite readings on what a figure's group knows (the triangle, the square, new names, the star, the quaternion group) are the same question with few points. The triangle and the star are linked. New here: the whole plane, the planes over the fractions and with $\sqrt2$, the ball. The reading `dev.grp.portrait.corners-inside.only-the-table` begins with the same scene and is linked. The long page "constructible" (in pull request 2177) also turns a pentagon into its star, by the choice of a crossing in a drawing; here it is a renaming of all motions at once. The reading `dev.geo.affine.lines.where-did-it-go` asks about maps that only keep lines.

## Checked, and not

`check.mjs` tests by numbers: the table of the box, and that only one way to sort its letters fits; the dictionary, three mirrors, the middle lines, three points, five and four midpoints for 500 random choices; the rules for $\sqrt2$; the equation for the pentagon; the dials; the axes of the ball; the things found again from the swaps for up to five things; doubling the part of a turn that belongs to 5, for several denominators; the half turns of the ball piece. It proves none of the general statements.
