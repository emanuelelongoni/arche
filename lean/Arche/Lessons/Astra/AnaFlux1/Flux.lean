import Arche.Lessons.Astra.AnaFlux1.Shared

namespace Arche.Lessons.Astra.AnaFlux1.Flux

open Arche.Lessons.Forms.Divergence Arche.Lessons.Astra.AnaFlux1.Shared
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

lemma centre {F : Space → Space} (cf : Continuous F) (rf : Radial F) : F 0 = 0 := by
  obtain ⟨h, hf⟩ := rf
  have odd : F = fun x => -F (-x) := by
    refine cf.ext_on (dense_compl_singleton (0 : Space)) (by fun_prop) ?_
    intro x hx
    change x ≠ 0 at hx
    simp [hf _ hx, hf _ (neg_ne_zero.mpr hx)]
  have h0 := congrFun odd 0
  simp only [neg_zero] at h0
  ext i
  have hh := congrArg (fun y : Space => y i) h0
  simpa using (neg_eq_self.mp (show -(F 0 i) = F 0 i from hh.symm))

lemma flux {F : Space → Space} (cf : ContDiff ℝ 1 F) {h : ℝ → ℝ}
    (hf : ∀ x : Space, x ≠ 0 → F x = h ‖x‖ • (‖x‖⁻¹ • x)) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : Space) r, divergence F x) =
      r^2 * ((σ 3).real univ * h r) := by
  have e (θ : S 3) : ⟪F (0 + r • θ.val), θ.val⟫ = h r := by
    have ht := mem_sphere_zero_iff_norm.mp θ.property
    have hrθ : ‖r • θ.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ht, mul_one]
    have hn := norm_pos_iff.mp (hr.trans_eq hrθ.symm)
    rw [zero_add, hf _ hn, hrθ, inv_smul_smul₀ hr.ne', real_inner_smul_left,
      real_inner_self_eq_norm_sq, ht, one_pow, mul_one]
  rw [ballFlux 0 hr F (fun _ _ => cf.contDiffAt)]
  simp only [e, integral_const, smul_eq_mul]

theorem unique {F G : Space → Space} (cf : ContDiff ℝ 1 F) (cg : ContDiff ℝ 1 G)
    (rf : Radial F) (rg : Radial G) (eq : ∀ x, divergence F x = divergence G x) : F = G := by
  funext x
  by_cases hx : x = 0
  · rw [hx, centre cf.continuous rf, centre cg.continuous rg]
  obtain ⟨h, hf⟩ := rf
  obtain ⟨g, hg⟩ := rg
  have hr := norm_pos_iff.mpr hx
  have e := flux cf hf hr
  rw [funext eq, flux cg hg hr] at e
  let : NeZero (σ 3) := ⟨Measure.toSphere_ne_zero _⟩
  have eh := mul_left_cancel₀ (measureReal_univ_ne_zero (μ := σ 3))
    (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') e)
  rw [hf _ hx, hg _ hx, eh]

end Arche.Lessons.Astra.AnaFlux1.Flux
