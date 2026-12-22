# Irreducible products and powers

Original arguments for the factorisation material on physical pages 119–122, 144 and 145 of Roman, Ring Theory (2022). The R index records the individual comparisons and corrections.

In FactorPowers.lean, a multiset forgets order. Its image in the monoid of associates forgets unit changes. The positive counts of this image are exactly the reduced power data. For exponent arithmetic normalizedFactors chooses one representative per class. Changing a representative transfers a unit power to the coefficient. The existence theorem chooses a normalization and requires no normalization data from the caller.

The quadratic theorem takes the explicit four-factor calculation Arche.PrincipalTests.factorizations as a premise. The separate composition check applied it to that declaration. The descent theorem proves existence without that premise. The reported checks concern Lean declarations and do not assign a review status.
