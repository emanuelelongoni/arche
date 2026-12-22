# Division with the divisor on the right

The formal variable commutes with the coefficients. The coefficient ring itself need not commute. Evaluation uses the order in which the coefficients occur to the left of powers of the input.

## Scope of the checks

- RightDivision.lean normalises the divisor by multiplying by the inverse leading coefficient on the left. The recursion subtracts a multiple with the divisor on the right. Uniqueness compares the two remainders by degree. The linear result includes the zero ring, the value at zero, uniqueness and the right factor criterion. The field theorem in the vanishing cluster has its own proof by differences of powers.
- PolynomialDivisionTests.lean treats full division as existence for every nonzero divisor. The equivalence with invertibility of all nonzero coefficients includes two applications to constant divisors. For fields, the degree pair uses the existing nonzero subtype of Euclid.lean. The two failures use coefficient comparisons in the residues modulo four and in the integers.
- PolynomialRootCount.lean extracts one right factor from a polynomial with a root. Mathlib supplies the multiplicity law for products and the singleton root multiset of a linear factor. The recursion uses the degree drop. The count of distinct roots then bounds each finite selection and excludes infinitely many roots of a nonzero polynomial.
- QuadraticResidues.lean gives the completed-square identity, the two inverse equations and the test for the denominator. The two residue equations are equivalences over all fifteen inputs. The second uses maps to the two prime residue rings and a finite check of the lifts. The explicit witness uses the same class in both equations.

The four modules are in lean/Arche/Lessons/Rings. The note on the bibliography distinguishes two questions without treating a paper title as a proof.
