import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Atlas

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Proper
open Atlas Set

/-- Each chart contributes only its closed unit disk in the slope direction. -/
def patch (k : ℕ) (b : Bool) (K : Set Four) : Set Plane :=
  {p | ‖p.2‖ ≤ 1 ∧ (chart k b p).1 ∈ K}

lemma compact_patch (k : ℕ) (b : Bool) (K : Set Four) (hK : IsCompact K) :
    IsCompact (patch k b K) := by
  have hc : IsClosed (patch k b K) :=
    (isClosed_le continuous_snd.norm continuous_const).inter
      (hK.isClosed.preimage (chart_cont k b).fst)
  have hw := hK.image (rev_cont b).fst.fst
  apply (hw.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset hc
  intro p hp
  refine ⟨⟨(chart k b p).1, hp.2, ?_⟩, ?_⟩
  · simp [chart, cone]
  · simpa [Metric.mem_closedBall] using hp.1

theorem certificate (k : ℕ) (hk : 2 ≤ k) (K : Set Four) (hK : IsCompact K) :
    IsCompact (Atlas.X k ∩ Prod.fst ⁻¹' K) := by
  have cover : Atlas.X k ∩ Prod.fst ⁻¹' K = ⋃ b, chart k b '' patch k b K := by
    ext x
    constructor
    · rintro ⟨⟨b, p, rfl⟩, hx⟩
      change (chart k b p).1 ∈ K at hx
      by_cases ht : ‖p.2‖ ≤ 1
      · exact mem_iUnion.mpr ⟨b, p, ⟨ht, hx⟩, rfl⟩
      have hn : p.2 ≠ 0 := by intro h; simp [h] at ht
      have he : chart k b p = chart k (!b) (trans k p) := by
        simpa using switch hk (!b) p hn
      refine mem_iUnion.mpr ⟨!b, trans k p, ⟨?_, he ▸ hx⟩, he.symm⟩
      simpa only [Atlas.trans, norm_inv] using inv_le_one_of_one_le₀ (le_of_not_ge ht)
    · intro hx
      obtain ⟨b,p,hp,rfl⟩ := mem_iUnion.mp hx
      exact ⟨⟨b,p,rfl⟩, hp.2⟩
  rw [cover]
  exact isCompact_iUnion fun b => (compact_patch k b K hK).image (chart_cont k b)

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Proper
