import Arche.Lessons.Derivatives.Sign

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.UnderYourFeet.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.deriv.sign.under-your-feet`, stated in the section
"One point alone" (a positive slope at one point).
-/

/-- The claim `m5`. Only the slope `d` at the one point 0 is assumed; the function need not have a
slope, or be continuous, anywhere else. -/
theorem certificate (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ h, 0 < h → h < δ → f 0 < f h) ∧ (∀ h, -δ < h → h < 0 → f h < f 0) := by
  have near := Arche.Lessons.Derivatives.Sign.compareZero (f := f) (by rwa [hf.deriv])
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 near)
  refine ⟨δ, hδ, fun h h0 h1 => (H ?_ h0.ne').2 h0, fun h h1 h0 => (H ?_ h0.ne).1 h0⟩
  · rwa [Real.dist_eq, sub_zero, abs_of_pos h0]
  · rw [Real.dist_eq, sub_zero, abs_of_neg h0]
    linarith

end Arche.Developments.UnderYourFeet.Claim5
