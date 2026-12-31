import Mathlib

set_option autoImplicit false

open Complex ComplexConjugate Set

namespace Arche.Lessons.Astra.GeoEight1.Reflect

/-- Agreement on the real ray above two extends across the half-plane. -/
lemma agree {a : ℝ} (ha : a < 2) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | a < s.re}) (hg : DifferentiableOn ℂ g {s | a < s.re})
    (he : ∀ t : ℝ, 2 < t → f t = g t) : EqOn f g {s | a < s.re} := by
  have ho : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd ho) (convex_halfSpace_re_gt a).isPreconnected
    (show ((2 : ℝ) : ℂ) ∈ {s : ℂ | a < s.re} from ha) ?_
  have h : (2 : ℝ) ∈ closure (Ioi (2:ℝ)) := by simp
  apply closure_mono _ (image_closure_subset_closure_image continuous_ofReal ⟨_,h,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨he t ht, fun hx => (ne_of_gt ht) (ofReal_injective hx)⟩

lemma real (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | -1 < s.re})
    (he : ∀ s : ℝ, 2 < s → (h s).im = 0) : ∀ s : ℝ, -1 < s → (h s).im = 0 := by
  have ho : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const continuous_re
  have hc : DifferentiableOn ℂ (conj ∘ h ∘ conj) {s | -1 < s.re} := by
    intro z hz
    have hz' : conj z ∈ {s : ℂ | -1 < s.re} := hz
    exact (differentiableAt_conj_conj_iff.mpr (hh.differentiableAt (ho.mem_nhds hz'))).differentiableWithinAt
  have heq := agree (by norm_num : (-1:ℝ) < 2) hh hc (by
    intro t ht
    apply Complex.ext <;> simp [he t ht])
  intro s hs
  have hi := congrArg Complex.im (heq (show (s : ℂ) ∈ {z : ℂ | -1 < z.re} from hs))
  simp only [Function.comp_apply, conj_ofReal, conj_im] at hi
  linarith

end Arche.Lessons.Astra.GeoEight1.Reflect
