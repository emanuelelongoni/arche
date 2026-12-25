import Arche.Lessons.First.W7Extensions.SumOfRoots

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "Where every element has an equation". The degree 6 is caught from two sides, by the
number of products and by divisibility.
-/

open Polynomial IntermediateField Module
open Arche.Lessons.First.W7Extensions

/-- The claim `m3`. Here `r` is the real cube root of 3. -/
theorem certificate :
    ∃ r : ℝ, r = (3 : ℝ) ^ (1 / 3 : ℝ) ∧ r ^ 3 = 3 ∧
      -- the degrees of the two roots, and of the field that they generate
      finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧ finrank ℚ ℚ⟮r⟯ = 3 ∧ minpoly ℚ r = X ^ 3 - 3 ∧
      finrank ℚ ℚ⟮√2, r⟯ = 6 ∧
      √2 ∉ ℚ⟮r⟯ ∧
      -- the sum generates the whole field, and its shortest equation is the one of the opening
      ℚ⟮√2 + r⟯ = ℚ⟮√2, r⟯ ∧
      minpoly ℚ (√2 + r) = X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1 := by
  obtain ⟨square, cube, -, -, -, same, -, min, -⟩ := SumOfRoots.sum_of_roots
  obtain ⟨-, d2⟩ := FalseFinite.finrank_root Nat.prime_two two_ne_zero (x := √(2 : ℝ))
    (by simp)
  obtain ⟨i3, d3⟩ := FalseFinite.finrank_root Nat.prime_three three_ne_zero
    (x := (3 : ℝ) ^ (1 / 3 : ℝ)) (by simpa using cube)
  refine ⟨_, rfl, cube, d2, d3, ?_, SumOfRoots.degree square cube, fun h => ?_, same, min⟩
  · have irr := FalseFinite.irreducible_X_pow_sub Nat.prime_three (n := 3) three_ne_zero
    have e : (X ^ 3 - C ((3 : ℕ) : ℚ) : ℚ[X]) = X ^ 3 - 3 := by rw [Nat.cast_ofNat, C_ofNat]
    rw [← e]
    exact (minpoly.eq_of_irreducible_of_monic irr
      (by rw [map_sub, map_pow, aeval_X, aeval_C, cube]; simp)
      (monic_X_pow_sub_C _ three_ne_zero)).symm
  · -- otherwise the degree 2 of `√2` would divide 3
    have := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr h)
    rw [d2, d3] at this
    omega

end Arche.Developments.SumOfTwoRoots.Claim3
