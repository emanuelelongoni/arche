# Principal generation

The statements, proofs and exercises are original drafts for the units in the R chapter 2 index. The file `lean/Arche/Lessons/Rings/PrincipalExamples.lean` gives the following certificates in `Arche.PrincipalExamples`.

- `integers` uses the additive subgroup division proof. This supplies a direct proof for the catalogue statement formerly quoted. The inherited ascending chain certificate still uses Mathlib for the integer principal ideal theorem.
- `polynomialNorm` proves division by degree induction, cancelling the leading term with a monomial at each subtraction. `polynomial` uses the catalogue Euclidean generator theorem and normalisation by the leading coefficient, then compares degrees and leading coefficients for uniqueness. `series` uses the order, factorisation and constant coefficient unit tests in Mathlib.
- `intPolynomial` compares constant and linear coefficients and tests the omitted square. `twoVariables` works in the iterated polynomial ring and compares the outer degree and linear coefficient.
- `residue` uses the least positive representative. `residuePID` treats the trivial and composite moduli separately and proves the domain condition by applying prime divisibility to the integer representatives.
- `evenClass`, `maximal` and `evenProducts` model ideals as additive subgroups inside the even integers with the required absorption. `zeroRingLaws` checks the modified rational product and `rational` transfers the catalogue result about maximal additive subgroups.
