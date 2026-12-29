import Mathlib

noncomputable section
open Set MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Area

abbrev Point := EuclideanSpace ℝ (Fin 2)

def region (a b s : ℝ) (lower : Bool) : Set Point :=
  {z | z 0 ∈ Icc a (a+s) ∧ z 1 ∈ Icc b (b+s) ∧
    (if lower then z 1 - b ≤ z 0 - a else z 0 - a ≤ z 1 - b)}

private theorem inner (a b c d e x : ℝ) (hx : a ≤ x) :
    (∫ y in Icc b (b + (x-a)), c + d*x + e*y) =
      (c + d*a + e*b) * (x-a) + (d + e/2) * (x-a)^2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : b ≤ b+(x-a))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => (c + d*x)*y + e*y^2/2) _ (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · intro y _
    convert ((hasDerivAt_id' y).const_mul (c+d*x)).add
      ((((hasDerivAt_id' y).pow 2).const_mul e).div_const 2) using 1
    ring

private theorem outer (a b s c d e : ℝ) (hs : 0 < s) :
    (∫ x in Icc a (a+s), (c + d*a + e*b) * (x-a) + (d + e/2) * (x-a)^2) =
      s^2/2 * (c + d * (a + 2*s/3) + e * (b + s/3)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a+s)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (c+d*a+e*b)*(x-a)^2/2 + (d+e/2)*(x-a)^3/3) _
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · intro x _
    have hx := (hasDerivAt_id' x).sub_const a
    convert (((hx.pow 2).const_mul (c+d*a+e*b)).div_const 2).add
      (((hx.pow 3).const_mul (d+e/2)).div_const 3) using 1
    ring

private def triangle (a b s : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a (a+s) ∧ z.2 ∈ Icc b (b+s) ∧ z.2 - b ≤ z.1 - a}

private theorem tri (a b s c d e : ℝ) (hs : 0 < s) :
    (∫ z, (triangle a b s).indicator (fun z => c + d*z.1 + e*z.2) z
        ∂(volume.prod volume)) =
      s^2/2 * (c + d * (a + 2*s/3) + e * (b + s/3)) := by
  have hm : MeasurableSet (triangle a b s) := by
    unfold triangle
    simp only [ofPred_and]
    exact (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))
  have hi : IntegrableOn (fun z : ℝ × ℝ => c + d*z.1 + e*z.2)
      (triangle a b s) (volume.prod volume) := by
    apply IntegrableOn.mono_set (t := Icc a (a+s) ×ˢ Icc b (b+s))
    · exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (by fun_prop)
    · exact fun _ h => ⟨h.1,h.2.1⟩
  rw [integral_prod _ ((integrable_indicator_iff hm).mpr hi), ← outer a b s c d e hs, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc a (a+s)
  · rw [indicator_of_mem hx, ← inner a b c d e x hx.1, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with y
    have eq : (x,y) ∈ triangle a b s ↔ y ∈ Icc b (b+(x-a)) := by
      simp only [triangle, mem_ofPred_eq, mem_Icc] at *
      constructor
      · rintro ⟨_, ⟨h,_⟩, h'⟩
        exact ⟨h, by linarith⟩
      · rintro ⟨h,h'⟩
        exact ⟨hx, ⟨h, by linarith [hx.2]⟩, by linarith⟩
    simp only [indicator, eq]
  · simp [indicator, triangle, hx, -mem_Icc]

theorem integrate (a b s : ℝ) (hs : 0 < s) (lower : Bool) (c d e : ℝ) :
    (∫ z in region a b s lower, c + d * z 0 + e * z 1) =
      s^2/2 * (c + d * (a + (if lower then 2 else 1)*s/3) +
        e * (b + (if lower then 1 else 2)*s/3)) := by
  let f : Point ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow
  have hf : MeasurePreserving f volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hm : MeasurableSet (region a b s lower) := by
    unfold region
    cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true, ofPred_and]
    all_goals
      apply MeasurableSet.inter
      · exact (show Measurable (fun z : Point => z 0) by fun_prop) measurableSet_Icc
      apply MeasurableSet.inter
      · exact (show Measurable (fun z : Point => z 1) by fun_prop) measurableSet_Icc
      exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [← integral_indicator hm]
  cases lower
  · simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [show s^2/2 * (c + d*(a+s/3) + e*(b+2*s/3)) =
          s^2/2 * (c + e*(b+2*s/3) + d*(a+s/3)) by ring,
        ← tri b a s c e d hs, ← integral_prod_swap, ← hf.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    change _ = (triangle b a s).indicator (fun z => c + e*z.1 + d*z.2) (z 1, z 0)
    simp [region, triangle, indicator, and_left_comm, add_right_comm c]
  · simp only [ite_true, one_mul]
    rw [← tri a b s c d e hs, ← hf.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    change _ = (triangle a b s).indicator (fun z => c + d*z.1 + e*z.2) (z 0, z 1)
    simp [indicator, region, triangle]

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Area
