# Zero divisors on the two sides

Original exposition for #415. A side is named by the position of the candidate. Both the candidate and the other factor must be nonzero. The source index separates an element passing either test from an element passing both.

* ZeroSides.lean uses the two inherited cancellation tests for regularity, writes out the group laws on the nonzero subset and checks ring identities of pairs by equality of coordinates. The declaration mixed tests the two incorrectly grouped formulas on integer pairs.
* ZeroOperators.lean applies the coordinate proof to the right shift defined in FunctionExamples.lean on real sequences. It checks the projection in both orders and rules out any nonzero map killed by the shift on the left. In the matrix argument the two determinant criteria supply the row and column relations. The proof constructs both annihilating matrices by repeating the corresponding coefficients. The declaration shared builds a common annihilator as an outer product. The declaration repeated verifies the numerical example including the nonzero reverse product.
* MixedTriangles.lean defines the arithmetic on integer diagonals and a residue corner. Ring.ofMinimalAxioms receives both distributive laws. The two classifications expand different products. The corner witnesses when an odd entry acts use the identity u + u = 0 modulo 2. The declarations examples and exception check the examples and the excluded zero triple.
* The older right cancellation and unit arguments keep the declarations in ZeroDivisors.lean and WittConventions.lean.
