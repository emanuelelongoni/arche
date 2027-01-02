import Arche.Lessons.Next.N1Near.GermGenerators

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Smooth

open Filter Topology Arche.Lessons.Next.N1Near.GermGenerators

/-- A smooth germ vanishing at zero is a local coordinate precisely when
its linear coefficient is nonzero. Here Smooth means smooth on a neighbourhood. -/
theorem m5 (f : ℝ → ℝ) (hf : Smooth f) (h0 : f 0 = 0) :
    ((∃ g : ℝ → ℝ, Smooth g ∧ ∀ᶠ x in 𝓝 (0 : ℝ), x = f x * g x) ↔ deriv f 0 ≠ 0) ∧
    (deriv f 0 ≠ 0 → ∀ h : ℝ → ℝ, Smooth h → h 0 = 0 →
      ∃ k : ℝ → ℝ, Smooth k ∧ ∀ᶠ x in 𝓝 (0 : ℝ), h x = f x * k x) := by
  have coord : (∃ g : ℝ → ℝ, Smooth g ∧ ∀ᶠ x in 𝓝 (0 : ℝ), x = f x * g x) ↔
      deriv f 0 ≠ 0 := by
    constructor
    · rintro ⟨g, hg, he⟩ hz
      have df := (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      have dg := (hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      have d := (df.mul dg).congr_of_eventuallyEq (show id =ᶠ[𝓝 (0 : ℝ)] f * g from he)
      simpa [hz, h0] using d.unique (hasDerivAt_id (0 : ℝ))
    · intro hd
      obtain ⟨u, hu, hu0, e⟩ := integral f hf
      have ne := hu.self_of_nhds.continuousAt.eventually_ne (hu0 ▸ hd : u 0 ≠ 0)
      refine ⟨fun x => (u x)⁻¹, (hu.and ne).mono fun _ h => h.1.inv h.2, ?_⟩
      filter_upwards [ne, e] with x hx ex
      rw [h0, sub_zero] at ex
      rw [ex, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  refine ⟨coord, fun hd h hh hh0 => ?_⟩
  obtain ⟨g, hg, eg⟩ := coord.mpr hd
  obtain ⟨v, hv, _, ev⟩ := integral h hh
  refine ⟨fun x => g x * v x, (hg.and hv).mono fun _ h => h.1.mul h.2, ?_⟩
  filter_upwards [eg, ev] with x hx ex
  rw [hh0, sub_zero] at ex
  rw [ex, ← mul_assoc, ← hx]

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Smooth
