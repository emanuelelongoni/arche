import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Discs
open MeasureTheory Metric Set Real

lemma area (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall a R) = π * R^2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR]
  simp [mul_comm]

lemma crescent (a b : ℂ) {R : ℝ} (hR : 0 < R) :
    volume.real (closedBall a R \ closedBall b R) ≤
      π * (2 * R * dist a b + dist a b ^ 2) := by
  have sub : closedBall a R ⊆ closedBall b (R + dist a b) := by
    intro x hx
    exact (dist_triangle x a b).trans (add_le_add_left (mem_closedBall.mp hx) _)
  refine (measureReal_mono (sdiff_subset_sdiff_left sub)
    (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)).trans ?_
  rw [measureReal_sdiff (closedBall_subset_closedBall (le_add_of_nonneg_right dist_nonneg))
    measurableSet_closedBall measure_closedBall_lt_top.ne, area _ (by positivity), area _ hR.le]
  exact le_of_eq (by ring)

lemma rotate (f : ℂ → ℂ) (a : ℂ) (R θ : ℝ) :
    (∫ x in closedBall (0 : ℂ) R, f (a + circleMap 0 1 θ * x)) =
      ∫ x in closedBall a R, f x := by
  let u : Circle := Circle.exp θ
  let T := rotation u
  have h := (measurePreserving_add_left (volume : Measure ℂ) a).comp T.measurePreserving
  have he : MeasurableEmbedding ((a + ·) ∘ T) :=
    (Homeomorph.addLeft a).measurableEmbedding.comp T.toHomeomorph.measurableEmbedding
  have hp : ((a + ·) ∘ T) ⁻¹' closedBall a R = closedBall (0 : ℂ) R := by
    ext x
    simp [mem_closedBall, dist_eq_norm]
  have hi := h.setIntegral_preimage_emb he f (closedBall a R)
  rw [hp] at hi
  simpa only [Function.comp_apply, T, rotation_apply, u, Circle.coe_exp, circleMap,
    Complex.ofReal_one, one_mul, zero_add] using hi

lemma discMean {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) {R : ℝ} (hr : 0 < R) :
    (∫ x in closedBall a R, f x) = (π * R^2) • f a := by
  let F (θ : ℝ) (x : ℂ) := f (a + circleMap 0 1 θ * x)
  have hc : Continuous (Function.uncurry F) := by
    apply hf.continuous.comp (f := fun p : ℝ × ℂ => a + circleMap 0 1 p.1 * p.2)
    unfold circleMap
    fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 (2*π))).prod (volume.restrict (closedBall 0 R))) := by
    rw [Measure.prod_restrict]
    refine (hc.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := 0) (b := 2*π)).prod (isCompact_closedBall 0 R))).mono_set ?_
    exact prod_mono uIoc_subset_uIcc (Subset.refl _)
  have hm (x : ℂ) : (2 * π)⁻¹ • (∫ θ in 0..2 * π, F θ x) = f a := by
    have d : Differentiable ℂ (fun w : ℂ => f (a + w*x)) := by fun_prop
    have v := DiffContOnCl.circleAverage (c := (0:ℂ)) (R := 1) d.diffContOnCl
    simpa only [circleAverage_def, zero_mul, add_zero, F] using v
  have e := congrArg (fun y : ℂ => (2 * π)⁻¹ • y) (intervalIntegral_integral_swap hi)
  have rot (θ : ℝ) : (∫ x in closedBall (0 : ℂ) R, F θ x) = ∫ x in closedBall a R, f x :=
    rotate f a R θ
  simp_rw [rot] at e
  rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ (by positivity),
    ← integral_smul] at e
  simp_rw [hm, setIntegral_const, area _ hr.le] at e
  exact e

theorem certificate {f : ℂ → ℂ} {M R : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ w, ‖f w‖ ≤ M) (z : ℂ) (hr : 0 < R) :
    volume.real (closedBall z R \ closedBall (0 : ℂ) R) ≤ π * (2 * R * ‖z‖ + ‖z‖^2) ∧
    ‖f z - f 0‖ ≤ 2 * M * π * (2 * R * ‖z‖ + ‖z‖^2) / (π * R^2) := by
  refine ⟨by simpa using crescent z 0 hr,?_⟩
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  let C (a b : ℂ) := ∫ x in closedBall a R \ closedBall b R, f x
  have bound (a b : ℂ) : ‖C a b‖ ≤ M * (π * (2 * R * dist a b + dist a b ^ 2)) :=
    (norm_setIntegral_le_of_norm_le_const
      (measure_mono sdiff_subset |>.trans_lt measure_closedBall_lt_top)
      (fun x _ => hb x)).trans (mul_le_mul_of_nonneg_left (crescent a b hr) hm)
  have both (a b : ℂ) : (∫ x in closedBall a R ∩ closedBall b R, f x) + C a b =
      (π * R^2) • f a :=
    (integral_inter_add_sdiff measurableSet_closedBall
      (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall a R))).trans
      (discMean hf a hr)
  have e := both 0 z
  rw [inter_comm] at e
  have h : (π * R^2) • (f z - f 0) = C z 0 - C 0 z := by
    rw [smul_sub, ← both z 0, ← e, add_sub_add_left_eq_sub]
  have v := (norm_sub_le (C z 0) (C 0 z)).trans (add_le_add (bound z 0) (bound 0 z))
  rw [← h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), dist_zero_right,
    dist_zero_left] at v
  rw [le_div_iff₀ (by positivity)]
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Discs

