# Finite ring dichotomy and norms

Original exposition for #414. The R index records physical pages and print corrections.
The proofs in `Arche.Lessons.Rings.FiniteDichotomy` use the following models.

| Units | Mathematical reading | Declarations |
|---|---|---|
| R.e1.5 | Integer casts and distributivity in ZMod, including modulus one | residues |
| R.e1.21 | Existing Bézout proof and sufficient direction in the Frobenius material | inherited |
| R.e1.22.norm and R.e1.22.units | Integer coordinate pairs with imaginary generator squaring to minus one, squared norm expanded on products, then bounded coordinates and explicit inverses | gaussian, gaussianUnits |
| R.e1.30 | For a noncoprime representative the modulus divided by the gcd supplies the annihilator | residueDivisor |
| R.t1.31 | Divisor includes both nonzero tests. Subtract inputs to detect collisions and use finiteness to hit one | dichotomy |
| R.n1.finite-hypothesis and R.x1.11 | One calculation underlies the witness and solution | two |
| R.t1.36 | Exclude the zero-divisor case in the finite classification | finiteDomain |
| R.e1.37 and R.t1.38 | Use the field test above modulus one, then the gcd criterion and proper divisors | fieldTest, residueField |

Run `lake env lean Arche/Lessons/Rings/FiniteDichotomy.lean` inside the Lean project.
