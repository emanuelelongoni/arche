import Arche.Lessons.Astra.AnaSpreadHeatWave1.Shared

namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Mass
open Shared Real MeasureTheory

lemma unitMass {t : ℝ} (ht : 0 < t) : Integrable (K t) ∧ (∫ x, K t x) = 1 := by
  have e : K t = fun x => 1 / √(4*π*t) * exp (-(4*t)⁻¹*x^2) := by
    ext x
    unfold K
    congr 2
    ring
  rw [e]
  refine ⟨(integrable_exp_neg_mul_sq (b := (4*t)⁻¹) (by positivity)).const_mul _,?_⟩
  rw [integral_const_mul,integral_gaussian,div_inv_eq_mul,
    show π * (4*t) = 4*π*t by ring,one_div,inv_mul_cancel₀ (by positivity)]

lemma slice {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (_hf : Continuous f) (hi : Integrable f)
    (x : ℝ) : Integrable (fun y => K t (x-y)*f y) := by
  apply hi.bdd_mul (c := 1 / √(4*π*t))
    (show Continuous (fun y => K t (x-y)) by unfold K; fun_prop).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (by unfold K; positivity)]
  unfold K
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

lemma mass {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) :
    Integrable (u t f) ∧ (∫ x, u t f x) = ∫ y, f y := by
  obtain ⟨hk,hm⟩ := unitMass ht
  have eq (y a : ℝ) : (∫ x, K t (x-y)*a) = a := by
    rw [integral_mul_const,integral_sub_right_eq_self,hm,one_mul]
  have hn (x : ℝ) : ‖K t x‖ = K t x := by
    rw [Real.norm_eq_abs,abs_of_pos (by unfold K; positivity)]
  have h : Integrable (Function.uncurry (fun x y => K t (x-y)*f y)) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry (fun x y => K t (x-y)*f y)) := by
      unfold Function.uncurry K
      fun_prop
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun y => (hk.comp_sub_right y).mul_const (f y)),?_⟩
    simpa only [Function.uncurry_apply_pair,norm_mul,hn,eq] using
      (show Integrable (fun y => ‖f y‖) from hi.norm)
  refine ⟨h.integral_prod_left,?_⟩
  unfold u
  rw [integral_integral_swap h]
  simp only [eq]

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Mass
