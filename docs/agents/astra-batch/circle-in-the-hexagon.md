# The circle in the hexagon (brief 21)

Eight proofs, one witness and one solution, from docs/commissions/trust-2026-12/21-circle-in-the-hexagon.md. In this order:

1. `prob.finite.subspace-set.proof`: finite linear algebra. The sum of the squares of the minors is the formula of Cauchy and Binet.
2. `comb.lozenges.packed-start.proof`: from `comb.tableaux.paths` and a determinant that column operations bring to that of Vandermonde.
3. `comb.lozenges.walks.proof`: tilings and families of walks. Choose the definition of a tiling so that it is easy to see that it is the one of `comb.lozenges.hexagon`.
4. `comb.lozenges.one-line.proof`, then `comb.lozenges.low-modes.proof`: finite, polynomials of a degree less than the number of places.
5. `lin.spectral.slow-band.proof`: closed walks, moments and the approximation theorem of Weierstrass. It does not need the lozenges.
6. `comb.lozenges.triangle.proof`: from 4 and 5, with the identities of the exact replay in `library/evidence/replays/`.
7. `comb.lozenges.ellipse.proof`: one quadratic form in two variables, and the six outer pieces.
8. `comb.lozenges.typical.proof`: variance and dominated convergence.
9. `comb.lozenges.false-every-tiling.witness` and `x.comb.lozenges.two-ways-out.solution`: short.

The claims m1 to m11 in the `mathematics.yaml` of the reading `dev.comb.lozenges.triangle.no-one-arranged` and its nine first drills are certified and attached. The second and the third pass of the reading (1 and 2 January 2027) brought new mathematics, which is open:

- m12, an entry of the determinant as a common factor times a polynomial of the degree n - 1;
- m13, where the levels on the middle line lie;
- m14, the triangle of a point is the shadow of a tilted equilateral triangle, and r is the sine of the tilt. Begin here;
- m15, the same for the other hexagons;
- m16, and with it the drill `equal-distance`;
- m17, the tilted triangles lie on half a ball.

To review first: step 6 of the ellipse (why each outer piece is connected), the slow band, and step 1 of `comb.lozenges.typical.proof`.
