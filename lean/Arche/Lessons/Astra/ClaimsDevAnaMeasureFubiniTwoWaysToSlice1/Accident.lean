import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Accident

def f (x y : ℝ) := x*y / (x^2 + y^2)^2
def S := Icc (-1 : ℝ) 1

lemma slice (x : ℝ) : IntegrableOn (f x) S ∧ (∫ y in S, f x y) = 0 := by
  have hc : Continuous (f x) := by
    by_cases hx : x = 0
    · subst x; simp [show f 0 = fun _ => 0 by ext; simp [f]]; exact continuous_const
    · unfold f
      have h : Continuous (fun y : ℝ => (x^2+y^2)^2) := by fun_prop
      exact (continuous_const.mul continuous_id).div h (fun y => pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))))
  refine ⟨hc.continuousOn.integrableOn_Icc, ?_⟩
  have ho (y : ℝ) : f x (-y) = -f x y := by simp [f, neg_div]
  have he := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) (f x)
  simp only [ho, intervalIntegral.integral_neg, neg_neg] at he
  rw [S, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  linarith

private lemma point {x y : ℝ} (hx : 0 < x) (hy : y ∈ Icc x (2*x)) :
    1/(25*x^2) ≤ |f x y| := by
  have h0 := hx.trans_le hy.1
  have up : x^2+y^2 ≤ 5*x^2 := by nlinarith [hy.2]
  apply le_trans _ (le_abs_self _)
  unfold f
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    1 * (x^2+y^2)^2 ≤ 1 * (5*x^2)^2 := by gcongr
    _ = x*x*(25*x^2) := by ring
    _ ≤ x*y*(25*x^2) := by gcongr; exact hy.1

/-- The strip x ≤ y ≤ 2x supplies a harmonic lower bound. -/
lemma strip {x : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ)) :
    1/x ≤ 25 * ∫ y in S, |f x y| := by
  obtain ⟨h0,h1⟩ := hx
  have sub : Icc x (2*x) ⊆ S := Icc_subset_Icc (by linarith) (by linarith)
  have hi : IntegrableOn (fun y => |f x y|) S := (slice x).1.abs
  have h : (∫ _y in Icc x (2*x), 1/(25*x^2)) ≤ ∫ y in S, |f x y| :=
    (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hi.mono_set sub)
      measurableSet_Icc (fun y hy => point h0 hy)).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => sub h))
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h
  calc
    1/x = 25*((2*x-x)*(1/(25*x^2))) := by field_simp; ring
    _ ≤ _ := by gcongr

lemma infinite :
    (∫⁻ p in S ×ˢ S, ENNReal.ofReal |f p.1 p.2|) = ∞ := by
  by_contra h
  let F := fun p : ℝ × ℝ => |f p.1 p.2|
  have hm : Measurable F := by unfold F f; fun_prop
  have hi : Integrable F (volume.restrict (S ×ˢ S)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_nonneg _)).mp h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have ho : IntegrableOn (fun x => 25 * ∫ y in S, |f x y|) S :=
    hi.integral_prod_left.const_mul _
  have sub : Ioo 0 (1/2 : ℝ) ⊆ S := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have bad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 (1/2)) := by
    refine (ho.mono_set sub).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), ← one_div]
    exact strip hx
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 1/2)).mp bad)

theorem certificate :
    f 0 0 = 0 ∧ Measurable (Function.uncurry f) ∧
    (∀ x, IntegrableOn (f x) S ∧ (∫ y in S, f x y) = 0) ∧
    (∀ y, IntegrableOn (fun x => f x y) S ∧ (∫ x in S, f x y) = 0) ∧
    (∫⁻ p in S ×ˢ S, ENNReal.ofReal |f p.1 p.2|) = ∞ := by
  refine ⟨by simp [f], by unfold Function.uncurry f; fun_prop, slice, ?_, infinite⟩
  intro y
  have he : (fun x => f x y) = f y := by ext x; unfold f; rw [mul_comm x, add_comm]
  simpa only [he] using slice y

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Accident
