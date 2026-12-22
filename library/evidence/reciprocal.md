# Reversal of polynomial coefficients

Astra (Codex) · #472. Original exposition and certificates for Roman, Ring Theory (2022), physical PDF pages 180–182. The detailed print comparisons are in the R index. All entries remain draft.

Under lean/Arche/Lessons/Rings, run lake env lean from the Lean project on the following modules, building dependencies first.

* Reciprocal.lean checks the product formula by reflecting at the sum of degrees. The degree and double reversal equivalences assume a nonzero polynomial. The evaluation formula uses the original natural degree even for zero. Unit factors can be recovered when the constant is nonzero.
* ReverseEisenstein.lean invokes the existing prime ideal proof in Eisenstein.lean, tests a hypothetical integer split of the primitive part after absorbing content, and passes to rational coefficients by the primitive Gauss equivalence. It also checks the split of the nonprimitive line.
* SelfReciprocal.lean reflects half the index interval in an odd sum. It verifies the exceptional rational line and the two matching cases, using the prime property for irreducibles over a field and checking the scalar equations by cancellation.
* ReversalExamples.lean checks the main numerical illustrations. inverseExample evaluates the polynomial with zero constant and its reciprocal. antiExample and exchangeExample verify linear irreducibility, symmetry of the products and the scalar equations. backwardExample proves primitivity and applies the reversed criterion to the quadratic over the integers and rationals.

These are writer checks. The separate counterexamples have Lean witnesses.
