import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.contract.picard.one-future`, stated in
the section "How far do two films part?".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The bound from below: the bound from above for the films played backwards from the time `t`. -/
theorem below {n : ℕ} {F : States n → States n} {L T : ℝ} (hF : Tame L F) {x y : ℝ → States n}
    (hx : TrueOn F T x) (hy : TrueOn F T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x 0 - y 0‖ * Real.exp (-(L * t)) ≤ ‖x t - y t‖ := by
  have h := parting hF.neg (hx.mono ht.2).reverse (hy.mono ht.2).reverse (right_mem_Icc.2 ht.1)
  simp only [sub_self, sub_zero] at h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 h

/-- The claim `m9`. -/
theorem certificate (n : ℕ) (T : ℝ) (x y : ℝ → States n) :
    (∀ (F : States n → States n) (L : ℝ), (∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, ‖x 0 - y 0‖ * Real.exp (-(L * t)) ≤ ‖x t - y t‖ ∧
          ‖x t - y t‖ ≤ ‖x 0 - y 0‖ * Real.exp (L * t)) ∧
        -- different true films never meet
        (x 0 ≠ y 0 → ∀ t ∈ Icc 0 T, x t ≠ y t)) ∧
    -- the tea backwards
    ((∀ t ∈ Icc 0 T, HasDerivWithinAt x (x t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y t) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, ‖x t - y t‖ = ‖x 0 - y 0‖ * Real.exp t) := by
  refine ⟨fun F L hF hx hy => ⟨fun t ht => ⟨below hF hx hy ht, parting hF hx hy ht⟩,
    fun h0 t ht h => ?_⟩, fun hx hy t ht => ?_⟩
  · have := below hF hx hy ht
    rw [h, sub_self, norm_zero] at this
    exact this.not_gt (mul_pos (norm_sub_pos_iff.2 h0) (Real.exp_pos _))
  · -- the difference and `e^t (x(0) - y(0))` obey the same law and begin alike
    have tame : Tame 1 (fun p : States n => p) := fun p q => by rw [one_mul]
    have d : TrueOn (fun p => p) T fun t => x t - y t := fun s hs => (hx s hs).sub (hy s hs)
    have e : TrueOn (fun p => p) T fun t => Real.exp t • (x 0 - y 0) := fun s _ =>
      ((Real.hasDerivAt_exp s).smul_const _).hasDerivWithinAt
    have := trueOn_unique tame d e (by simp) ht
    simp only at this
    rw [this, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mul_comm]

end Arche.Developments.OneFuture.Claim9
