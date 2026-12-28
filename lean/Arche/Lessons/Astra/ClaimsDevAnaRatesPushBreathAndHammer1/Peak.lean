import Arche.Lessons.Astra.AnaRates1.Damped

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Peak
open Arche.Lessons.Astra.AnaRates1.Damped Real Filter Topology

theorem certificate {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (∀ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t ∧
      HasDerivAt v (1 - 2*c*v t - p^2*x t) t) → Tendsto x atTop (𝓝 (1/p^2))) ∧
    (2*c^2 ≥ p^2 → ∀ w : ℝ, 0 < w → R c p w < 1/p^2) := by
  constructor
  · intro x v hx
    obtain ⟨⟨d,⟨_,hd,sd⟩,_⟩,sol,_⟩ :=
      Arche.Lessons.Astra.AnaRates1.Damped.certificate hc hp hp
    obtain ⟨⟨u,hu⟩,decay⟩ := sol d hd sd
    let z := fun t => R c p p * cos (p*t-d)
    have h : Sol c p p (fun t => x t - 1/p^2 + z t) := by
      refine ⟨fun t => v t + u t,fun t => ⟨((hx t).1.sub_const _).add (hu t).1,?_⟩⟩
      convert (hx t).2.add (hu t).2 using 1
      unfold z
      field_simp
      ring
    have h' := (decay _ h).add (tendsto_const_nhds (x := 1/p^2))
    simpa [z] using h'
  · intro h w hw
    unfold R
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [Real.lt_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg w),pow_pos hw 4]
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Peak
