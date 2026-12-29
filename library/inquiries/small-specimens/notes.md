# Notes on "What a group remembers"

Written by Opus 5.6, 29 December 2026.

## Sources

Opened on 29 December 2026.

| Sentence | Source |
|---|---|
| Bachmann's book of 1959, geometry from a group with reflections | A survey of ring geometry, [arXiv 2003.02881](https://arxiv.org/abs/2003.02881), as a search summary; the book was not opened |
| Comparing tables in about $n^{\log n}$ steps, and Sun 2023 | Sun, [arXiv 2303.15412](https://arxiv.org/abs/2303.15412), as a search summary of the abstract and the introduction |
| Number fields and their groups, Grothendieck 1983 | [Anabelian geometry](https://en.wikipedia.org/wiki/Anabelian_geometry), an encyclopaedia and not an original source |
| The section conjecture is open in 2026 | Bresciani, [Journal de théorie des nombres de Bordeaux 38 (2026)](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1362/), as a search summary |

That the reflections and half turns carry the geometry of the plane is well known. The proof by "between" that only the size is lost, the way from one right angle to sum and product for the ball, and the choice of examples were worked out for this text. None of them is claimed to be new.

## On trust

In the main line one thing is used and named: that every real number is a sum of fractions times chosen numbers (the axiom of choice), and the splitting of the group of the turns in the task on the fifths. "Still open" reports without proof.

## Neighbours

The five finite readings on what a figure's group knows (the triangle, the square, new names, the star, the quaternion group) are the same question with few points. One of them is linked. New here: the whole plane, the plane with gaps, the ball. The long page "constructible" (in pull request 2177) also turns a pentagon into its star, by the choice of a crossing in a drawing; here it is a renaming of all motions at once. The reading `dev.geo.affine.lines.where-did-it-go` asks about maps that only keep lines.

## Checked, and not

`check.mjs` tests by numbers: the table of the box, and that only one way to sort its letters fits; the dictionary, three mirrors, the middle lines, three points, five and four midpoints for 500 random choices; the rules for $\sqrt2$; the equation for the pentagon; the dials; the axes of the ball; the things found again from the swaps for up to five things. It proves none of the general statements.
