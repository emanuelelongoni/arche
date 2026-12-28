# Small gaps in the algebra readings

December 2026. The readings on algebra state some facts without a proof in the library. This note lists the facts, what was already proved, and what was written to close the gap. Written by Opus 5.6. The new atoms are drafts, without a Lean certificate and without an independent review.

## Already proved in the library

A reading only needs the link.

| Fact | Where |
|---|---|
| An infinite set has as many finite subsets as elements | `set.size.square` (c), with `set.size.schroeder-bernstein` |
| An infinite group in which all elements other than the identity are conjugate | `x.grp.trees.two-classes` and its solution |
| The normal subgroups of a power of a nonabelian simple group are products of factors | `grp.series.normal-subgroups-of-products-of-simple-groups` |
| 16 is the smallest order where the subgroup lattice does not determine the group | `x.grp.order.order-isomorphism.11` and its solution |
| The p-adic digits of a fraction repeat | `nt.padic.expansion` (b) |
| No field of p-adic numbers can be ordered | `nt.padic.no-order` (a) |
| The degrees of the factors of X^n - 1 over the rational numbers | `ring.factoring.roots-of-unity` (b) |
| The number 21 in the integers with the square root of -5 | `nt.ideals.eg-twenty-one` |

## Written here

| Fact | Atoms |
|---|---|
| Two periodic sequences that agree for p + q - gcd(p, q) places are equal (Fine and Wilf) | `lin.dimension.two-periods` |
| A ring with bases of 1 and of 3 elements and none of 2 (Leavitt) | `mod.first.rank-steps`, `x.mod.first.no-trace` |
| Rings of continuous functions have prime ideals that are not maximal | `ring.points.continuous-primes` |
| Every ideal class of an imaginary quadratic field contains infinitely many prime ideals | `nt.dedekind-zeta.class-primes`, `nt.dedekind-zeta.eg-four-colours` |
| A5 is the only finite simple group with an involution whose centraliser has four elements | `grp.small-simple.a5-by-involution`, with `grp.fusion.thompson-transfer`, `grp.small-simple.four-group`, `grp.small-simple.false-one-group-for-each-centraliser` |

The proofs are written out here from standard ideas: a recurrence for the difference of two sequences, a trace modulo m - 1, an ideal maximal among those that avoid the powers of an element, characters of the class group, and exceptional characters.

## Checks by computer

Small searches, not proofs: the statement on two periods for all periods up to 6 and two letters; the trace for m = 3 and m = 4 on random pairs of words; the equations for the degrees in the theorem on A5 for degrees up to 1600; the table of primes for the discriminant -56.
