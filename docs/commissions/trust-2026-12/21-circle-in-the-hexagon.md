# The circle between order and disorder

Written by Opus 5.6 on 28 December 2026. The treatise `cubes` tells the theorem of Cohn, Larsen and Propp on trust: in a very large hexagon nearly all coverings with lozenges are ordered outside the inscribed circle and mixed inside. These entries prove it, for every shape of the hexagon.

## What the library had
- MacMahon's number of the coverings (`comb.paths.macmahon`), determinants for paths that do not meet (`comb.tableaux.paths`), the formula of Cauchy and Binet, the determinant of Vandermonde, the spectral theorem for symmetric matrices, the approximation theorem of Weierstrass, dominated convergence, the inequality of Chebyshev.
- Nothing about what a random covering looks like. A search for Lean proofs outside had found nothing either (trust list of 28 December 2026).

## The proof
Cohn, Larsen and Propp solve a variational problem. The proof here takes another way.

1. `comb.lozenges.walks`, `packed-start`, `one-line`. A covering is a family of walks that never meet. Cut at a vertical line, both halves are counted by a product. So the law of the places on one line contains the squares of all differences.
2. `comb.lozenges.low-modes`. Hence the places are the random set that belongs to the first eigenvectors of a matrix with three diagonals. The matrix comes from a second difference that keeps the degree of polynomials. The polynomials of Hahn are behind it, and no formula for them is needed.
3. `lin.spectral.slow-band`. If such a matrix is nearly constant around a place, the share of the place in the low eigenvalues tends to an arccosine. The proof counts closed walks and uses Weierstrass.
4. `comb.lozenges.triangle`. For the point P let u₁, u₂, u₃ be the products of its distances from opposite sides of the hexagon. The proportions of the three kinds of lozenges near P are the angles of the triangle with the sides √u₁, √u₂, √u₃, divided by π. If there is no such triangle, only one kind remains.
5. `comb.lozenges.ellipse`. The triangle exists exactly inside an ellipse that touches the six sides, and for equal sides this is the inscribed circle.
6. `prob.finite.subspace-set` and `comb.lozenges.typical`. The number of places in a set on one line is a sum of independent tosses, so its variance is at most its mean. Therefore the counts stay near their means in all but a vanishing share of the coverings.

Beside the way: an example with 20 coverings (`eg-two`), a refuted claim (`false-every-tiling`: the empty room does not respect the circle), and a problem (`x.comb.lozenges.two-ways-out`).

## What is not claimed
- How fast the share of exceptions tends to zero. Cohn, Larsen and Propp give an exponential bound for the height function.
- That beyond the ellipse there are no exceptions at all, and what the border looks like on a small scale.
- That the description by a triangle is new. That proportions of lozenges are angles of a triangle is well known. The sides as products of distances from opposite sides were found here by calculation, and a short search did not find them in print.

## Literature
- H. Cohn, M. Larsen, J. Propp, *The shape of a typical boxed plane partition*, New York Journal of Mathematics 4 (1998), 137–165. The theorem.
- V. Gorin, *Nonintersecting paths and the Hahn orthogonal polynomial ensemble*, Functional Analysis and Its Applications 42 (2008), no. 3 (arXiv 0708.2349). The local limit in the hexagon.
- A. Borodin, G. Olshanski, *Asymptotics of Plancherel-type random partitions*, Journal of Algebra 313 (2007) (arXiv math/0610240). The method with difference operators.

The first paper was looked at in its online version, and Gorin's on 1 January 2027: the theorem, the static case and section 4 (a reader on the pull request had pointed to it). The paper of 1998 has the chance at a single place only as Conjecture 6.1. Gorin's Theorem 1 gives it, and his density is that of `comb.lozenges.triangle` in other coordinates. He uses the difference operator for the polynomials of Hahn too, and takes the limit by convergence of operators and a Fourier transform where the entries here count closed walks. The data of the third paper were checked in online lists; it was not read. The proofs in the entries are written out in full and do not refer to them.

## The reading

`dev.comb.lozenges.triangle.no-one-arranged`, "What does a tiling look like that nobody has arranged?", tells the whole way for the regular hexagon. Its inquiry `tilings` was only an outline and has a design now, `docs/proposals/levels/designs/tilings.yaml`. The other three readings of it are not written.
