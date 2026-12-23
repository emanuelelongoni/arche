import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Table

open Real

/-- Linear interpolation on one cell, with the step measured in radians. -/
lemma cell (a b x : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    |sin x - (sin a + (sin b - sin a) / (b-a) * (x-a))| ≤ (b-a)^2/8 := by
  let m := (sin b - sin a) / (b-a)
  let e := fun t => sin t - (sin a + m * (t-a))
  have ea : e a = 0 := by simp [e]
  have eb : e b = 0 := by
    unfold e m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  change |e x| ≤ _
  rcases hx.1.eq_or_lt with rfl | ha
  · rw [ea, abs_zero]; positivity
  rcases hx.2.eq_or_lt with rfl | hb
  · rw [eb, abs_zero]; positivity
  let c := e x / ((x-a)*(x-b))
  have hc : c * ((x-a)*(x-b)) = e x :=
    div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hb.ne))
  let g := fun t => e t - c * ((t-a)*(t-b))
  let d := fun t => cos t - m - c * ((t-b)+(t-a))
  have dg (t : ℝ) : HasDerivAt g (d t) t := by
    have da := (hasDerivAt_id' t).sub_const a
    have db := (hasDerivAt_id' t).sub_const b
    simpa [g, d, e] using! (((hasDerivAt_sin t).sub
      ((da.const_mul m).const_add (sin a))).sub ((da.mul db).const_mul c))
  have dd (t : ℝ) : HasDerivAt d (-sin t - c * 2) t := by
    simpa [d, one_add_one_eq_two] using! (((hasDerivAt_cos t).sub_const m).sub
      ((((hasDerivAt_id' t).sub_const b).add ((hasDerivAt_id' t).sub_const a)).const_mul c))
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have gx : g x = 0 := sub_eq_zero.mpr hc.symm
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_zero (f' := d) ha cg.continuousOn
    (by rw [gx]; simp [g, ea]) (fun t _ => dg t)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_zero (f' := d) hb cg.continuousOn
    (by rw [gx]; simp [g, eb]) (fun t _ => dg t)
  obtain ⟨t, _, et⟩ := exists_hasDerivAt_eq_zero (f' := fun t => -sin t - c*2)
    (hu.2.trans hv.1) (fun y _ => (dd y).continuousAt.continuousWithinAt)
    (eu.trans ev.symm) (fun y _ => dd y)
  have bound : |c| ≤ 1/2 := abs_le.mpr ⟨by linarith [sin_le_one t],
    by linarith [neg_one_le_sin t]⟩
  rw [← hc, abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
  rw [abs_mul, abs_of_pos (sub_pos.mpr ha), abs_of_neg (sub_neg.mpr hb)]
  nlinarith [sq_nonneg (2*x-a-b)]

/-- x.ana.approx.table.solution. Both guarantees apply on every table cell. -/
theorem table (a b x : ℝ) (hab : a < b) (hx : x ∈ Icc a b) :
    let err := |sin x - (sin a + (sin b - sin a) / (b-a) * (x-a))|
    err ≤ (b-a)^2/8 ∧
    ((b-a)^2/8 ≤ 0.000001 ↔ b-a ≤ √0.000008) ∧
    (b-a = π/180 → err ≤ 0.000039) ∧
    (b-a ≤ 0.16 * π/180 → err ≤ 0.000001) := by
  dsimp only
  refine ⟨cell a b x hab hx, ?_, ?_⟩
  · rw [Real.le_sqrt (sub_nonneg.mpr hab.le) (by norm_num)]
    constructor <;> intro h <;> linarith
  constructor <;> intro h <;> apply (cell a b x hab hx).trans
  · have hb : b-a ≤ 0.01746 := by linarith [pi_lt_d4]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 0.01746 + (b-a) by linarith)]
  · norm_num
    have hb : b-a ≤ 0.0028 := by linarith [pi_lt_d4]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 0.0028 + (b-a) by linarith)]

end Arche.Lessons.Approximation.Table
