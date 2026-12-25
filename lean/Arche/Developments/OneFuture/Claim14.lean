import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim14

/-!
Certificate for the claim `m14` of `dev.ana.contract.picard.one-future`, stated in
the problem "A law that is a little wrong".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The claim `m14`. -/
theorem certificate {n : ℕ} (F : States n → States n) (L : ℝ)
    (hF : ∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖) (T ε : ℝ) (x y y' : ℝ → States n)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    -- `y` is continuously differentiable, and its speed is wrong by at most `ε`
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) (cy' : ContinuousOn y' (Icc 0 T))
    (hε : ∀ t ∈ Icc 0 T, ‖y' t - F (y t)‖ ≤ ε) (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ ε * T * Real.exp (L * t) := by
  intro t ht
  have hF' : Tame L F := hF
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (hε t ht)
  have T0 : 0 ≤ T := ht.1.trans ht.2
  by_cases hL : 0 ≤ L
  swap
  · -- only for `n = 0`, where there is just one state
    have : ‖x t - y t‖ = 0 := by
      by_contra hn
      have pos := (norm_nonneg (x t - y t)).lt_of_ne' hn
      exact ((norm_nonneg _).trans (hF (x t) (y t))).not_gt
        (mul_neg_of_neg_of_pos (not_le.1 hL) pos)
    rw [this]; positivity
  have cx : ContinuousOn x (Icc 0 T) := TrueOn.continuousOn (F := F) hx
  have cy : ContinuousOn y (Icc 0 T) := fun s hs => (hy s hs).continuousWithinAt
  have cu : ContinuousOn (fun s => ‖y s - x s‖) (Icc 0 T) := (cy.sub cx).norm
  have cd : ContinuousOn (fun s => y' s - F (x s)) (Icc 0 T) :=
    cy'.sub (hF'.continuous.comp_continuousOn cx)
  -- `u(t) ≤ εt + L ∫ u ≤ εT + L ∫ u`
  have H : ∀ s ∈ Icc 0 T, ‖y s - x s‖ ≤ ε * T + L * ∫ z in (0 : ℝ)..s, ‖y z - x z‖ := by
    intro s hs
    have e := Gronwall.recover (x := fun z => y z - x z) cd
      (fun z hz => (hy z hz).fun_sub (hx z hz)) hs
    rw [h0, sub_self, sub_zero] at e
    have iu := Gronwall.integ cu hs
    calc ‖y s - x s‖ ≤ ∫ z in (0 : ℝ)..s, ‖y' z - F (x z)‖ := by
          rw [← e]; exact intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ z in (0 : ℝ)..s, (ε + L * ‖y z - x z‖) := by
          refine intervalIntegral.integral_mono_on hs.1 (Gronwall.integ cd.norm hs)
            (intervalIntegrable_const.add (iu.const_mul L)) fun z hz => ?_
          have hz' : z ∈ Icc 0 T := ⟨hz.1, hz.2.trans hs.2⟩
          rw [← sub_add_sub_cancel (y' z) (F (y z))]
          exact (norm_add_le _ _).trans (add_le_add (hε z hz') (hF _ _))
      _ = ε * s + L * ∫ z in (0 : ℝ)..s, ‖y z - x z‖ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (iu.const_mul L),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, mul_comm s]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hs.2 e0) _
  rw [norm_sub_rev]
  simpa using Gronwall.gronwall cu hL H ht

end Arche.Developments.OneFuture.Claim14
