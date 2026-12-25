import Arche.Lessons.First.W1Types.Terms

set_option autoImplicit false

namespace Arche.Developments.NameTheNumbers.Claim1

/-!
Certificate for the claim `m1` of `dev.logic.objects.evidence.name-the-numbers`, stated in the opening
and at the end of the section "The merchant". The computations are those of the certificate of
`logic.typed.proofs`. That `√2 ^ √2` is irrational (Gelfond and Schneider) is quoted by the page and
not proved here.
-/

open Arche.Lessons.First.W1Types

/-- The number `c = √2 ^ √2` of the opening, a power of real numbers. -/
noncomputable def c : ℝ := (√2 : ℝ) ^ (√2 : ℝ)

/-- The claim `m1`. -/
theorem certificate :
    -- `c ^ √2 = √2 ^ (√2 · √2) = √2 ^ 2 = 2`
    (c ^ (√2 : ℝ) = (√2 : ℝ) ^ (√2 * √2 : ℝ) ∧ (√2 : ℝ) ^ (√2 * √2 : ℝ) = √2 ^ 2 ∧
      (√2 : ℝ) ^ 2 = 2) ∧
    -- if `c` is rational, then `√2` and `√2` are two numbers as wanted
    ((∃ r : ℚ, (r : ℝ) = c) → Irrational √2 ∧ ∃ r : ℚ, (r : ℝ) = (√2 : ℝ) ^ (√2 : ℝ)) ∧
    -- if `c` is irrational, then `c` and `√2` are
    (Irrational c → Irrational c ∧ Irrational √2 ∧ ∃ r : ℚ, (r : ℝ) = c ^ (√2 : ℝ)) ∧
    -- so there are irrational `a`, `b` with `a ^ b` rational
    (∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ∃ r : ℚ, (r : ℝ) = a ^ b) ∧
    -- the numbers `a = √2` and `b = 2 log₂ 3` are irrational, and `a ^ b = 2 ^ (log₂ 3) = 3`
    (Irrational √2 ∧ Irrational (2 * Real.logb 2 3) ∧
      (√2 : ℝ) ^ (2 * Real.logb 2 3) = 2 ^ Real.logb 2 3 ∧ (2 : ℝ) ^ Real.logb 2 3 = 3) := by
  have sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (2 : ℝ) ^ Real.logb 2 3 = 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have two : c ^ (√2 : ℝ) = 2 := Terms.power_of_power
  obtain ⟨n1, n2, n3⟩ := Terms.named_powers
  refine ⟨⟨(Real.rpow_mul (Real.sqrt_nonneg 2) _ _).symm, ?_, sq⟩, fun h => ⟨n1, h⟩,
    fun h => ⟨h, n1, 2, by rw [two]; norm_num⟩, Terms.irrational_powers, n1, n2, n3.trans h3.symm, h3⟩
  rw [Real.mul_self_sqrt (by norm_num), Real.rpow_two]

end Arche.Developments.NameTheNumbers.Claim1
