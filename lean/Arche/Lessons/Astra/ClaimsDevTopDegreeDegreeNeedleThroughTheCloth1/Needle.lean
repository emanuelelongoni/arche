import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Needle
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped Interval
theorem certificate (a b p r : ℝ) (φ f D : ℝ → ℝ) (hc : Continuous φ)
    (hs : ∀ y ∉ Icc (p-r) (p+r), φ y = 0) (mass : (∫ y, φ y) = 1)
    (hf : ContinuousOn f [[a,b]]) (hd : ContinuousOn D [[a,b]])
    (der : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (D x) x)
    (ha : f a < p-r) (hb : p+r < f b) :
    (∫ x in a..b, φ (f x) * D x) = 1 := by
  have h : p-r ≤ p+r := by
    by_contra hn
    have hz : φ = 0 := funext fun y => hs y (fun hy => hn (hy.1.trans hy.2))
    simp [hz] at mass
  have incl : Function.support φ ⊆ Ioc (f a) (f b) := by
    intro y hy
    have m : y ∈ Icc (p-r) (p+r) := by by_contra n; exact hy (hs y n)
    exact ⟨ha.trans_le m.1, m.2.trans hb.le⟩
  change (∫ x in a..b, (φ ∘ f) x * D x) = 1
  rw [intervalIntegral.integral_comp_mul_deriv'' hf
    (fun x hx => (der x hx).hasDerivWithinAt) hd hc.continuousOn,
    intervalIntegral.integral_of_le (ha.le.trans (h.trans hb.le)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      by_contra hn
      exact hy (incl hn)), mass]

end
end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Needle
