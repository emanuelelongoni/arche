import Mathlib

open Filter MeasureTheory Real Set
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI2.Limit

noncomputable section

def kernel (s t : ℝ) : ℝ := exp (2*π*t) * exp (-π*s*t)
def h (s : ℝ) : ℝ := 4*sin (π*s/2)^2*(∫ t in Ioi 0, kernel s t)

private theorem convergence (s : ℝ) (hs : 2 < s) :
    IntegrableOn (kernel s) (Ioi 0) ∧
    (∫ t in Ioi 0, kernel s t) = 1/(π*(s-2)) := by
  have he : kernel s = fun t => exp (-(π*(s-2))*t) := by
    funext t
    rw [kernel, ← exp_add]
    congr 1
    ring
  have hn : -(π*(s-2)) < 0 := neg_neg_of_pos (mul_pos pi_pos (sub_pos.mpr hs))
  rw [he]
  refine ⟨integrableOn_exp_mul_Ioi hn 0, ?_⟩
  rw [integral_exp_mul_Ioi hn 0]
  simp

private theorem sine_square (s : ℝ) : sin (π*s/2)^2 = sin (π*(s-2)/2)^2 := by
  rw [show π*s/2 = π*(s-2)/2+π by ring, sin_add_pi, neg_sq]

private theorem sine_bound (s : ℝ) : sin (π*s/2)^2 ≤ (π/2)^2*(s-2)^2 := by
  rw [sine_square, show (π/2)^2*(s-2)^2 = (π*(s-2)/2)^2 by ring]
  exact sin_sq_le_sq

private theorem right_limit : Tendsto (fun s => h s/(s-2)) (𝓝[>] 2) (𝓝 π) := by
  have hz : Tendsto (fun s : ℝ => π*(s-2)/2) (𝓝[>] 2) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => π*(s-2)/2) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := (2 : ℝ)) (s := Ioi 2)
  have he : ∀ᶠ s : ℝ in 𝓝[>] 2, 2 < s := self_mem_nhdsWithin
  have hz' : Tendsto (fun s : ℝ => π*(s-2)/2) (𝓝[>] 2) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz
    filter_upwards [he] with s hs
    exact ne_of_gt (div_pos (mul_pos pi_pos (sub_pos.mpr hs)) (by norm_num))
  have hsine := tendsto_sin_div_nhdsNE_zero.comp hz'
  have ht : Tendsto (fun s : ℝ => π*(sin (π*(s-2)/2)/(π*(s-2)/2))^2)
      (𝓝[>] 2) (𝓝 π) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := π)).mul (hsine.pow 2)
  apply ht.congr'
  filter_upwards [he] with s hs
  have hp := pi_ne_zero
  have hsub : s-2 ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [h, sine_square, (convergence s hs).2]
  field_simp [hp, hsub]
  ring

theorem which_line :
    (∀ s > 2, IntegrableOn (kernel s) (Ioi 0) ∧
      (∫ t in Ioi 0, kernel s t) = 1/(π*(s-2))) ∧
    sin (π*(2 : ℝ)/2)^2 = 0 ∧
    (∀ s : ℝ, sin (π*s/2)^2 ≤ (π/2)^2*(s-2)^2) ∧
    (¬ ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 2, h s ≤ C*(s-2)^2) ∧
    Tendsto (fun s => h s/(s-2)) (𝓝[>] 2) (𝓝 π) := by
  refine ⟨convergence, by simp, sine_bound, ?_, right_limit⟩
  rintro ⟨C, hC⟩
  have he : ∀ᶠ s : ℝ in 𝓝[>] 2, 2 < s := self_mem_nhdsWithin
  have hle : ∀ᶠ s : ℝ in 𝓝[>] 2, h s/(s-2) ≤ C*(s-2) := by
    filter_upwards [he, hC] with s hs hb
    apply (div_le_iff₀ (sub_pos.mpr hs)).mpr
    convert hb using 1
    ring
  have hl : Tendsto (fun s : ℝ => C*(s-2)) (𝓝[>] 2) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => C*(s-2)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := (2 : ℝ)) (s := Ioi 2)
  exact (not_le_of_gt pi_pos) (le_of_tendsto_of_tendsto right_limit hl hle)

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI2.Limit
