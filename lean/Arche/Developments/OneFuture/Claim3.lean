import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.contract.picard.one-future`, stated in
the section "Two wrong films".
-/

open Set Filter Topology Function

/-- The claim `m3`. -/
theorem certificate :
    -- the tea: `L = 1`
    (∀ p q : ℝ, |(-p) - (-q)| = |p - q|) ∧
    -- the backward bucket: no `L`
    (¬ ∃ L : ℝ, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |2 * √p - 2 * √q| ≤ L * |p - q|) ∧
    -- the comparison of `0` with a height `h`
    (∀ h : ℝ, 0 < h → |2 * √h - 2 * √0| = 2 * √h ∧ 2 * √h = 2 / √h * h) := by
  have key (h : ℝ) (hh : 0 < h) : |2 * √h - 2 * √0| = 2 * √h ∧ 2 * √h = 2 / √h * h := by
    refine ⟨by rw [Real.sqrt_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)], ?_⟩
    have := Real.sqrt_pos.2 hh
    rw [div_mul_eq_mul_div, eq_div_iff this.ne', mul_assoc, Real.mul_self_sqrt hh.le]
  refine ⟨fun p q => by rw [neg_sub_neg, abs_sub_comm], ?_, key⟩
  rintro ⟨L, H⟩
  -- at the height `h = 1/(|L| + 1)²` the factor `2/√h` is `2(|L| + 1)`
  have r : 0 < |L| + 1 := by positivity
  have h := H ((1 / (|L| + 1)) ^ 2) 0 (sq_nonneg _) le_rfl
  rw [(key _ (by positivity)).1, Real.sqrt_sq (by positivity), sub_zero,
    abs_of_nonneg (sq_nonneg (1 / (|L| + 1))), sq, ← mul_assoc] at h
  have := le_of_mul_le_mul_right h (by positivity)
  rw [mul_one_div, le_div_iff₀ r] at this
  linarith [le_abs_self L]

end Arche.Developments.OneFuture.Claim3
