# The densest packing in eight dimensions

Written by Opus 5.6 on 27 December 2026. The owner asked on that day for the mathematics that the atlas page "The same short list" still takes on trust. This is one of three pieces: no packing of equal balls in eight dimensions is denser than the lattice E₈.

## The chain

1. `ana.transform.poisson-lattice`: Poisson's formula for a lattice in n variables, for continuous functions with a bound for f and its transform. Derivatives are not needed, so nobody has to show that the function of the last step is a Schwartz function.
2. `geo.eight.periodic`, `geo.eight.linear-bound`: periodic packings are enough, and one function bounds them all. `geo.eight.equality` and `geo.eight.one-sign` say what such a function must look like.
3. `nt.modforms.level-two`, `nt.modforms.derivatives`: three series with divisor sums, exchanged by S and T, and Ramanujan's equations with their counterparts for the three series.
4. `geo.eight.functional-equation`, `geo.eight.double-zeros`: one theorem for both signs of the eigenvalue. `geo.eight.two-solutions` gives a solution for each sign.
5. `geo.eight.inequality`, `geo.eight.magic`, `geo.eight.theorem`.

## Sources

- Henry Cohn, Noam Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157 (2003), arXiv math/0110009. The bound, for periodic packings with Poisson summation.
- Maryna Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017), arXiv 1603.04246. The two functions, their integrals along paths, their zeros and values.
- Seewoo Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*, arXiv 2406.14659. The quotient is monotone. The factorisation used here is in its appendix on the inequality in dimension 8.
- Sidharth Hariharan and others, arXiv 2604.23468, the report on the formal proof.

## Where the text goes its own way

- One theorem treats both signs. The paper treats the two functions separately. With Φ(z) = εz²ϱ(−1/z) both satisfy ϱ(z+1) = εϱ(z) and Φ(z+1) − 2Φ(z) + Φ(z−1) = 2ϱ(z), and the two proofs become one.
- The three functions U, V, W (the fourth powers of the theta functions θ₂, θ₃, θ₄) are defined by divisor sums. Their behaviour under S and T then follows from that of E₂, and Jacobi's identity V = U + W is a comparison of coefficients. Theta functions are mentioned only in a remark.
- The derivatives of U and W come from two linear equations, which one gets by differentiating Δ = (UVW)²/256 and E₄ = U² + UW + W².
- In arXiv 1603.04246 the formula for the second function as a real integral (the last proposition on b) has the factor 4i where its own definition gives −4i. Here the sign was derived again and checked by numerical integration. It decides which inequality is needed for which sign.

## What was computed

`library/evidence/replays/packing-eight.py` checks, with floating point numbers, the identities between the forms, the derivatives, both functional equations, the expansions, the two integrals against each other for |x|² = 2.5 and 3, the values at 0 and √2, and the inequality at several points. This is a test against slips and proves nothing.

## The formal proof that exists

The main branch of `thefundamentaltheor3m/Sphere-Packing-Lean` still had gaps (`sorry`) on 21 December 2026, the main theorem among them. A version without `sorry` in its proofs is the branch `gauss` of `math-inc/Sphere-Packing-Lean`, commit `a6042330f897685ee6cd6d7a01e36e2460d60b18` of 2 March 2026, Lean 4.28.0, Mathlib v4.28.0, Apache 2.0. It was read here, not built. Archē uses Lean 4.37.0 and a later Mathlib, so files cannot simply be copied.

| Atom | There | Difference |
|---|---|---|
| `ana.transform.poisson-lattice` | `PoissonSummation_Lattices` in `CohnElkies/Prereqs.lean` | Schwartz functions there, continuous functions with a bound here |
| `geo.eight.periodic` | `PeriodicSpherePacking.density_eq'` in `Basic/PeriodicPacking/DensityFormula.lean`, `periodic_constant_eq_constant` in `BoundaryControl.lean` | The latter compares suprema |
| `geo.eight.linear-bound` | `LinearProgrammingBound` in `CohnElkies/LPBound.lean` | Schwartz functions, radius 1 |
| `nt.modforms.derivatives` (b) | `ramanujan_E₂`, `ramanujan_E₄`, `ramanujan_E₆` in `ModularForms/Derivative.lean` | |
| `nt.modforms.derivatives` (c) | `ModularForms/ThetaDerivIdentities.lean` | H₂, H₄ there are U, W here |
| `nt.modforms.level-two` | `jacobi_identity` in `ModularForms/JacobiTheta.lean`, `ModularForms/Lv1Lv2Identities.lean` | Defined by theta functions there |
| `geo.eight.functional-equation` | `MagicFunction/a/Eigenfunction`, `MagicFunction/b/Eigenfunction` | Two theorems there, one here |
| `geo.eight.double-zeros`, `geo.eight.magic` | `MagicFunction/a/SpecialValues.lean`, `MagicFunction/b/SpecialValues.lean`, `MagicFunction/g/CohnElkies` | |
| `geo.eight.inequality` | `FG_inequality_2`, `FmodG_rightLimitAt_zero` in `ModularForms/FG/Inequalities.lean` | F and G are the same. There the positivity comes from a second derivative or its asymptotics, here from a factorisation |
| `geo.eight.theorem` | `MainTheorem` in `MainTheorem.lean`, `E8Packing_density` in `E8/Packing.lean` | |
