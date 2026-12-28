import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Bounds

open Real

private lemma compareZero (f g : ℝ → ℝ) (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hg x (interior_subset hx))
  simpa only [hz] using hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (Set.mem_Ici.mpr hu) hu

private lemma tanhDeriv (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show tanh = (fun t => sinh t / cosh t) from funext tanh_eq_sinh_div_cosh]
  convert h using 1
  field_simp [(cosh_pos x).ne']

private lemma tanhUpper {u : ℝ} (hu : 0 ≤ u) : tanh u ≤ u := by
  apply sub_nonneg.mp
  refine compareZero (fun x => x - tanh x) (fun x => 1 - (1 - tanh x ^ 2))
    (by simp) (fun x => (hasDerivAt_id' x).sub (tanhDeriv x)) ?_ hu
  intro x _
  simpa using sq_nonneg (tanh x)

private lemma tanhLower {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ tanh u := by
  apply sub_nonneg.mp
  refine compareZero (fun x => tanh x - (x - x ^ 3 / 3))
    (fun x => x ^ 2 - tanh x ^ 2) (by simp) ?_ ?_ hu
  · intro x
    have d := hasDerivAt_id' x
    convert (tanhDeriv x).sub (d.sub ((d.pow 3).div_const 3)) using 1
    ring
  · intro x hx
    have h : 0 ≤ tanh x := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos x).le
    exact sub_nonneg.mpr (pow_le_pow_left₀ h (tanhUpper hx) 2)

private lemma logDeriv (x : ℝ) : HasDerivAt (fun t => log (cosh t)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

theorem certificate :
    (0.92 < √(1 - exp (-2)) ∧ √(1 - exp (-2)) < 0.94) ∧
    ∀ u : ℝ, 0 ≤ u →
      u ^ 2 / 2 - u ^ 4 / 12 ≤ log (cosh u) ∧ log (cosh u) ≤ u ^ 2 / 2 := by
  constructor
  · have h : 7 < exp 2 ∧ exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      constructor <;> nlinarith [exp_one_gt_d9, exp_one_lt_d9, exp_pos 1]
    have hlo : 1 / 8 < exp (-2) := by
      rw [exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (exp_pos _) h.2
    have hhi : exp (-2) < 1 / 7 := by
      rw [exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h.1
    have hs := Real.sq_sqrt (show 0 ≤ 1 - exp (-2) by linarith)
    constructor <;> nlinarith [Real.sqrt_nonneg (1 - exp (-2))]
  intro u hu
  constructor
  · apply sub_nonneg.mp
    refine compareZero (fun x => log (cosh x) - (x ^ 2 / 2 - x ^ 4 / 12))
      (fun x => tanh x - (x - x ^ 3 / 3)) (by simp) ?_
      (fun _ hx => sub_nonneg.mpr (tanhLower hx)) hu
    intro x
    have d := hasDerivAt_id' x
    convert (logDeriv x).sub (((d.pow 2).div_const 2).sub ((d.pow 4).div_const 12))
      using 1
    ring
  · apply sub_nonneg.mp
    refine compareZero (fun x => x ^ 2 / 2 - log (cosh x))
      (fun x => x - tanh x) (by simp) ?_ (fun _ hx => sub_nonneg.mpr (tanhUpper hx)) hu
    intro x
    convert (((hasDerivAt_id' x).pow 2).div_const 2).sub (logDeriv x) using 1
    ring

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Bounds
