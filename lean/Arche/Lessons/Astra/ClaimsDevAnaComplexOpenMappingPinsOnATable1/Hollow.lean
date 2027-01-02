import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Hollow

open Set Filter Topology

/-- Only use the reciprocal near a, since f may have zeros elsewhere in U. -/
theorem certificate {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (nc : ¬ ∃ c : ℂ, EqOn f (fun _ => c) U) (ha : a ∈ U)
    (hmin : IsLocalMinOn (fun z => ‖f z‖) U a) : f a = 0 := by
  by_contra hn
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z := by
    filter_upwards [ho.mem_nhds ha] with z hz
    exact (hf z hz).differentiableAt (ho.mem_nhds hz)
  have nz := hd.self_of_nhds.continuousAt.eventually_ne hn
  have d : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f⁻¹ z := by
    filter_upwards [hd,nz] with z hz en using hz.inv en
  have m : IsLocalMin (norm ∘ f) a := hmin.isLocalMin (ho.mem_nhds ha)
  have p : IsLocalMax (norm ∘ f⁻¹) a := by
    apply (m.inv (nz.mono fun _ h => norm_pos_iff.mpr h)).congr
    exact Eventually.of_forall fun z => by simp
  have e : f =ᶠ[𝓝 a] (fun _ => f a) := by
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm d p] with z hz using inv_inj.mp hz
  exact nc ⟨f a, (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hc.isPreconnected ha e⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Hollow
