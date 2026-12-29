import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Height
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global Rotation

/-- Step 6. A uniform height bound would force a uniform speed
bound as well, by two applications of the mean value theorem. -/
theorem speed_bound {q x : ℝ → ℝ} (s : Solution q x) (h : ∀ t, |q t| ≤ 2)
    {C : ℝ} (b : ∀ t, 0 ≤ t → |x t| ≤ C) (t : ℝ) (p : 0 ≤ t) :
    |deriv x t| ≤ 4*C := by
  have C0 := (abs_nonneg _).trans (b t p)
  have f (u : ℝ) (hu : 0 ≤ u) : |deriv (deriv x) u| ≤ 2*C := by
    rw [eq_neg_of_add_eq_zero_left (s.2.2 u),abs_neg,abs_mul]
    exact mul_le_mul (h u) (b u hu) (abs_nonneg _) (by norm_num)
  obtain ⟨r,⟨l,u⟩,e⟩ := exists_deriv_eq_slope x (show t < t+1 by linarith)
    s.1.continuous.continuousOn s.1.differentiableOn
  have m : |deriv x r| ≤ 2*C := by
    rw [e,add_sub_cancel_left,div_one]
    exact (abs_sub _ _).trans (by linarith [b (t+1) (by linarith),b t p])
  obtain ⟨w,⟨a,_⟩,d⟩ := exists_deriv_eq_slope (deriv x) l
    s.2.1.continuous.continuousOn s.2.1.differentiableOn
  have n : |deriv x r - deriv x t| ≤ 2*C := by
    rw [← (eq_div_iff (sub_pos.mpr l).ne').mp d,abs_mul,abs_of_pos (sub_pos.mpr l)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : r-t ≤ 1)).trans
      (f w (by linarith))
  rw [← sub_sub_cancel (deriv x r) (deriv x t)]
  exact (abs_sub _ _).trans (by linarith)

lemma pump_bound {ε : ℝ} (h : |ε| ≤ 1) (t : ℝ) : |pump ε t| ≤ 2 := by
  have e := mul_le_mul h (Real.abs_cos_le_one (2*t)) (abs_nonneg _) zero_le_one
  unfold pump
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_one]
  linarith

lemma on_periods {ε μ : ℝ} {v : ℂ} (e : X (pump ε) π v = μ • v) (k : ℕ) :
    X (pump ε) (k*π) v = μ^k • v := by
  induction k with
  | zero => simp [(matrix (pump_cont ε)).1]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,shift (pump_cont ε) (periodic ε),mat_apply,e,
      map_smul,ih,smul_smul,pow_succ']

theorem higher {ε μ : ℝ} (a : |ε| ≤ 1) (m : μ < -1)
    {v : ℂ} (hv : v ≠ 0) (e : X (pump ε) π v = μ • v) :
    ∃ x, Solution (pump ε) x ∧ ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ C < |x t| := by
  let z := fun t => X (pump ε) t v
  let x := fun t => (z t).re
  obtain ⟨s,w⟩ := to_solution ((matrix (pump_cont ε)).apply v)
  refine ⟨x,s,fun C => ?_⟩
  by_contra! h
  have d := speed_bound s (pump_bound a) h
  have g : ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ 5*C := by
    intro t ht
    have wz : state x t = z t := congrFun w t
    rw [← wz]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [state_re,state_im]
    linarith [h t ht,d t ht]
  have mag : 1 < |μ| := lt_of_lt_of_le (by linarith : 1 < -μ) (neg_le_abs _)
  obtain ⟨k,large⟩ := pow_unbounded_of_one_lt (5*C/‖v‖) mag
  have b := g (k*π) (by positivity)
  rw [show z (k*π) = μ^k • v from on_periods e k,norm_smul,Real.norm_eq_abs,abs_pow] at b
  exact b.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr hv)).mp large)

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Height
