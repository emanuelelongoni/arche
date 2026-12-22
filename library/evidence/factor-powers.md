# Irreducible products and powers

Original arguments for the factorisation material on physical pages 119–122, 144 and 145 of Roman, Ring Theory (2022). The R index records the individual comparisons and corrections.

In FactorPowers.lean, a multiset forgets order. Its image in the monoid of associates forgets unit changes. A multiset of irreducible classes specifies a reduced power expression by its support and positive counts. The theorem collect lifts an arbitrary such expression for a nonunit and absorbs its outside unit into a factor.

Base describes an arbitrary finite set of pairwise nonassociate irreducibles. The value function takes the set, a unit and a natural exponent function, whose values off that set are irrelevant. Theorems common, divides, extrema, finiteDivisors, gcds and exercise choose a normalization internally when needed. The supplied representatives and their unit coefficients need no normalization. The theorem extendBase keeps all original representatives and uses fresh representatives only for classes absent from the first base. In the exercise, removePower uses primality to exclude the base prime from the residual product.

The quadratic theorem takes the explicit four-factor calculation Arche.PrincipalTests.factorizations as a premise. The separate composition check applied it to that declaration. The descent theorem proves existence without that premise. The reported checks concern Lean declarations and do not assign a review status.
