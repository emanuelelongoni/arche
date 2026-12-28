import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised

open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared
open Set Real Filter Topology

/-- In reciprocal coordinates the wave extends analytically across the
whole parameter line. Equal nonzero heights confine that parameter to
a compact interval. -/
private noncomputable def damp (u : ℝ) := exp (-(u^2)) * sin u

private lemma transform (x : ℝ) : wave x = damp (1/x) := by
  simp [wave,damp,neg_div]

theorem slope (x : ℝ) (hx : x ≠ 0) :
    deriv wave x = exp (-1/x^2) * (1/x)^2 * (2*(1/x)*sin (1/x) - cos (1/x)) := by
  have a := ((hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx)).exp
  have b := ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx).sin
  unfold wave
  refine (a.mul b).deriv.trans ?_
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

private lemma bound (u c : ℝ) (hc : c ≠ 0) (he : damp u = c) : |u| ≤ 1 / |c| := by
  have h : |c| ≤ exp (-(u^2)) := by
    rw [← he, damp, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  have hu : |u| ≤ exp (u^2) := by
    have e := Real.add_one_le_exp (u^2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1)]
  rw [le_div_iff₀ (abs_pos.mpr hc), mul_comm]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans h

theorem finite (c : ℝ) (hc : c ≠ 0) : (Shared.line c ∩ Shared.arc Shared.wave).Finite := by
  let r := 1 / |c|
  have hr : 0 < r := by unfold r; positivity
  have ha : AnalyticOnNhd ℝ damp (Icc (-r) r) := by
    intro u _
    unfold damp
    exact (analyticAt_rexp.comp ((analyticAt_id.pow 2).neg)).mul analyticAt_sin
  have hne : ¬ EqOn damp (fun _ => c) (Icc (-r) r) := by
    intro h
    have h0 := h (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)
    exact hc (by simpa [damp] using h0.symm)
  have h := (ha.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    isPreconnected_Icc).resolve_left hne
  have hs := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h
  refine (hs.image (fun u : ℝ => (1/u,c))).subset ?_
  rintro p ⟨⟨x,_,rfl⟩,⟨y,_,e⟩⟩
  simp only [graph,Prod.mk.injEq] at e
  obtain ⟨rfl,e⟩ := e
  rw [transform] at e
  refine ⟨1/y,⟨abs_le.mp (bound _ _ hc e),fun h => h e⟩,?_⟩
  simp [graph]

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised
