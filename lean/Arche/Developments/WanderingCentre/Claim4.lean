import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Arche.Developments.WanderingCentre.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.deriv.taylor.wandering-centre`, stated in the exercise
"Two ways to say it".

Both parts follow the exercise and use only the slope of the error, `error_slope`, and that the
error ends at 0, `error_self`.
-/

namespace Arche.Developments.WanderingCentre.Claim4

open Set Nat

/-- The claim `m4`. The interval `I` is open, bounded or not; `a` may lie on either side of `x`. -/
theorem certificate (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (_open : IsOpen I) (hI : I.OrdConnected)
    (h : ∀ k ≤ n, ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (a x : ℝ) (ha : a ∈ I) (hx : x ∈ I) :
    -- 1. if the last derivative is continuous, the error is an integral
    (ContinuousOn (iteratedDeriv (n + 1) f) I →
      f x - taylorPoly f n a x = ∫ t in a..x, (x - t) ^ n / n ! * iteratedDeriv (n + 1) f t) ∧
    -- 2. without this, there is a point strictly in between
    (a ≠ x → ∃ ξ ∈ Ioo (min a x) (max a x),
      f x - taylorPoly f n a x = iteratedDeriv (n + 1) f ξ / (n + 1)! * (x - a) ^ (n + 1)) := by
  have sub : uIcc a x ⊆ I := hI.uIcc_subset ha hx
  have slope : ∀ t ∈ uIcc a x,
      HasDerivAt (error f n x) (-(iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n)) t :=
    fun t ht => error_slope f n x t fun k hk => h k hk t (sub ht)
  constructor
  · intro cont
    -- the change of `E` is the area under its slope
    have area := intervalIntegral.integral_eq_sub_of_hasDerivAt slope
      (ContinuousOn.intervalIntegrable (by
        have := cont.mono sub
        fun_prop))
    rw [error_self, zero_sub, intervalIntegral.integral_neg, neg_inj] at area
    change error f n x a = _
    rw [← area]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  · intro ne
    -- the comparison with `G(t) = (x - t)^(n+1)`, which also ends at 0
    let G : ℝ → ℝ := fun t => (x - t) ^ (n + 1)
    have slopeG (t : ℝ) : HasDerivAt G (-((n + 1) * (x - t) ^ n)) t := by
      simpa using ((hasDerivAt_id' t).const_sub x).fun_pow (n + 1)
    have endG : G x = 0 := by simp [G]
    obtain ⟨ξ, hξ, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (error f n x)
      (fun t => -(iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n)) (min_lt_max.mpr ne)
      (fun t ht => (slope t ht).continuousAt.continuousWithinAt)
      (fun t ht => slope t (Ioo_subset_Icc_self ht)) G (fun t => -((n + 1) * (x - t) ^ n))
      (fun t _ => (slopeG t).continuousAt.continuousWithinAt) (fun t _ => slopeG t)
    have cross : G a * (iteratedDeriv (n + 1) f ξ / n ! * (x - ξ) ^ n) =
        error f n x a * ((n + 1) * (x - ξ) ^ n) ∧ x - ξ ≠ 0 := by
      rcases ne.lt_or_gt with lt | gt
      · rw [min_eq_left lt.le, max_eq_right lt.le] at e hξ
        rw [error_self, endG] at e
        exact ⟨by linarith, (sub_pos.mpr hξ.2).ne'⟩
      · rw [min_eq_right gt.le, max_eq_left gt.le] at e hξ
        rw [error_self, endG] at e
        exact ⟨by linarith, (sub_neg.mpr hξ.1).ne⟩
    refine ⟨ξ, hξ, ?_⟩
    change error f n x a = _
    -- the slope of `G` at `ξ` is not 0, and the powers cancel
    have nz : ((n : ℝ) + 1) * (x - ξ) ^ n ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero n cross.2)
    apply mul_right_cancel₀ nz
    rw [← cross.1, Nat.factorial_succ]
    simp only [G]
    push_cast
    field_simp

end Arche.Developments.WanderingCentre.Claim4
