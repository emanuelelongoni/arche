# Notes on "What the paper knows"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 29 and 30 December 2026. "Search" means that only the summary of a search result was read, not the source itself.

| Sentence | Source |
|---|---|
| Jackson 1821, Sylvester 1868; at least $n/2$ lines with two points for large $n$; the exceptions with 7 and 13 points; the statement that no others are known | B. Green, T. Tao, [On sets defining few ordinary lines](https://arxiv.org/abs/1208.4714), introduction. They write "It is possible that Theorem 1.2 remains true for all n with the exception of these two examples". The paper was printed in 2013: search |
| Melchior 1940; Sylvester 1893, the question asked again in 1943, Gallai 1944; that Melchior was noticed later | J. Lenchner, R. Sengupta, [In search of Melchior's ordinary points](https://arxiv.org/abs/2608.24656), introduction. The conjecture for all $n$ is called open there, in 2026 |
| Moulton 1902 | [Moulton plane](https://en.wikipedia.org/wiki/Moulton_plane) |
| Some point lies on at least $\frac n3 + 1$ lines, 2017 | Z. Han, [A note on weak Dirac conjecture](https://arxiv.org/abs/1701.06266), abstract |
| The like in every dimension, October 2026 | M. Kroeker, B. Lund, [Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415), abstract: $n + 1 - \frac{2n}{d+1}$ for points that span a space of dimension $d$, also over the complex numbers |
| Families of bent lines, none with more than $\frac{4n}9$ crossings | B. Lund, G. Purdy, J. Smith, [A pseudoline counterexample to the strong Dirac conjecture](https://arxiv.org/abs/1202.3110), abstract |
| Székely's way to the theorem of Szemerédi and Trotter | common knowledge; the proof is that of the atom |
| Jamison; Brouwer and Schrijver; planes with about $\frac43q$ points | M. De Boeck, G. Van de Voorde, [A new lower bound for the size of an affine blocking set](https://arxiv.org/abs/1804.09511), introduction, which names De Beule, Héger, Szőnyi and Van de Voorde for the last |
| Finite affine planes with $q$ points on each line (projective planes with $q+1$) are known for prime powers $q$ only, and $q = 12$ is open | [Projective plane](https://en.wikipedia.org/wiki/Projective_plane); search |
| Pappus of Alexandria | common knowledge |

**Look again before this goes online:** everything under "Still open", and the paragraph on the border between straight and bent lines.

## On trust

Nothing in the main line. Used with a link to the library: that $n$ points have at least $n$ lines, the crossing lemma, and the theorem of Szemerédi and Trotter. Reported without proof: that ten rows of nine coins are an old puzzle, the results of the last years named above, and everything under "Still open".

## Theorems

| Claim | Atom |
|---|---|
| Three diagonal points on a line exactly if $1 + 1 = 0$ | `geo.projective.quadrilateral` (the seventh row in other words) |
| Pappus with parallels, and the commutative law | `geo.plane.pappus` |
| At least one line with exactly two points | `geo.plane.sylvester-gallai` (weaker than Melchior's inequality) |
| As many lines as points | `comb.algebraic.lines` |
| The crossing lemma; Szemerédi and Trotter | `comb.probabilistic.crossing`, `comb.probabilistic.incidences` |
| Rich lines | `x.geo.incidence.rich-lines` with its solution |
| The plane of Moulton | `geo.projective.moulton` |
| Desargues, and that it gives numbers | `geo.plane.desargues`, `geo.coordinates.theorem` |
| A polynomial that is zero at all corners of a cube but one | `comb.algebraic.cube-planes` (a relative of the theorem on hitting every line) |

The main further claims of the text are in `mathematics.yaml`, without a certificate. Steps inside the proofs are not listed one by one.

## Neighbours

The six readings of `incidence` prove the theorem on a line with two points by a smallest distance, the crossing lemma, the bounds for lines, circles and joints, and the sums and products. None of them has the inequality of Melchior, two colours, bent lines, equations of drawings or the theorem of Beck. The last problem of `dev.geo.incidence.meet.thousand-and-nine` introduces sets that meet every line, shows that they have more than $q$ points and constructs one with $2q - 1$. Here it is proved that for a prime number nothing smaller will do. "A game with 81 cards" in `polynomial-choices` uses that values decide a polynomial, for another end. The reading `dev.geo.projective.moulton.half-of-glass` has the plane of Moulton, that two points have one line there, and Pappus and Desargues as laws of numbers. Here the plane is the example of bent lines that keep all theorems about shores, and the page links to the reading. The treatise `horizon` calculates with arrows for conics.

## Checked, and not

`check.mjs` tests by numbers: systems of rows that reach the bound of the rule for 7, 8 and 9 names, by a search that stops there (the bound itself is a count); drawings with 6, 7 and 10 rows; the eight coins modulo all primes up to 19, with exactly these eight rows; the arrows of Pappus; the number of pieces of two arrangements; Melchior's inequality and the theorem on two colours for 1807 random sets of points, and that the second sheet has the same numbers; all paintings of the planes with 7 and 13 points; that the broken line computed for two points, not one above the other, contains both (not that it is the only one), that straight lines close the figure of Pappus, that the broken ones in the picture do not, and that each two of the nine cross once; the lines of the planes modulo 2, 3, 5 and 7; that modulo 5 eight points never hit all 30 lines and nine can.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece at both widths. The pattern of eight rows of eight coins is said to be impossible on paper only. The independent reader found by a computer search that bent lines cannot have it either; the text does not say so, because the search has not been repeated. No Lean, and no review by Astra yet.
