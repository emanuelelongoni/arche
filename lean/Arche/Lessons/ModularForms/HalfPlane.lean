import Mathlib

open Complex Filter Topology
namespace Arche.Lessons.ModularForms.HalfPlane

abbrev HP : Set ℂ := {z | 0 < z.im}

lemma HP_open : IsOpen HP := isOpen_lt continuous_const continuous_im

/-- Two holomorphic functions on the upper half-plane that agree at the points `i t`
with `t > 0` are equal. -/
lemma eq_of_axis {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f HP) (hg : DifferentiableOn ℂ g HP)
    (h : ∀ t : ℝ, 0 < t → f (I*t) = g (I*t)) {z : ℂ} (hz : 0 < z.im) : f z = g z := by
  refine (hf.analyticOnNhd HP_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd HP_open) (convex_halfSpace_im_gt 0).isPreconnected
    (z₀ := I) (by simp) ?_ hz
  have c : Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht e
      apply ht
      have : (t : ℂ) = 1 := mul_left_cancel₀ I_ne_zero (by simpa using e)
      exact_mod_cast this
  refine c.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one (α := ℝ)))] with t ht
  exact h t ht

end Arche.Lessons.ModularForms.HalfPlane
