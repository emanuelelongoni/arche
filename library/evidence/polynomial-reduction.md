# Polynomial reduction and finite factor search

Original exposition for #470. Roman, Ring Theory (2022), physical pages 172–173, 177–180 and the terminology on 152. The index distinguishes the book’s name for reduction from errors in the formulas.

ReductionTests.lean handles the coefficient maps, translations, monic lifting, examples, corrected identities and the worked factor search. CubicCount.lean counts reducible monic cubics by root multisets and products with an irreducible quadratic. KroneckerSearch.lean proves completeness of the interpolation search and degree descent, with a finite trace up to a nonzero scalar for rational inputs.
