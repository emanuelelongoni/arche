import Arche.Lessons.Astra.ClaimsMeasure1.Cut

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.Astra.ClaimsMeasure1.Distances

open Arche.Lessons.Astra.ClaimsMeasure1.Cut

lemma compact_inside (A : Set C) (ha : Nearly A) (hp : 0 < price A) :
    ∃ K ⊆ A, IsCompact K ∧ 0 < volume K := by
  let B := (toMeasurable volume Aᶜ)ᶜ
  have hb : MeasurableSet B := (measurableSet_toMeasurable _ _).compl
  have hs : B ⊆ A := compl_subset_comm.mp (subset_toMeasurable volume Aᶜ)
  have he : volume B + volume Aᶜ = 1 := by
    simpa [B] using measure_add_measure_compl (μ := volume) hb
  have ha' := (one_cut A).mpr ha
  rw [price_eq, price_eq] at ha'
  rw [price_eq, (ENNReal.add_left_inj (measure_ne_top volume Aᶜ)).mp
    (ha'.trans he.symm)] at hp
  obtain ⟨K,hK,hc,hv⟩ := hb.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hp
  exact ⟨K, hK.trans hs, hc, hv⟩

lemma progression (K : Set C) (hc : IsCompact K) (hp : 0 < volume K) :
    ∀ᶠ g : C in 𝓝 0, ∃ y ∈ K, y + g ∈ K ∧ y + (g + g) ∈ K := by
  have h := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) hc hc.isClosed
    (ENNReal.half_pos hp.ne').ne'
  have hg : Tendsto (fun g : C => g + g) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : C => x + x) by fun_prop).tendsto 0
  filter_upwards [h, hg.eventually h] with g h1 h2
  let bad (t : C) := (fun x => x+t) ⁻¹' ((t +ᵥ K) \ K)
  have hm (t : C) : volume (bad t) = volume ((t +ᵥ K) \ K) := measure_preimage_add_right _ _ _
  have hb : volume (bad g ∪ bad (g+g)) < volume K := by
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hm, hm]
    exact (ENNReal.add_lt_add h1 h2).trans_eq (ENNReal.add_halves _)
  have hn : ¬ K ⊆ bad g ∪ bad (g+g) := fun hs => hb.not_ge (measure_mono hs)
  obtain ⟨x,hx,hb'⟩ := not_subset.mp hn
  have hh (t : C) (ht : x ∉ bad t) : x + t ∈ K := by
    by_contra h'
    exact ht ⟨Set.mem_vadd_set.mpr ⟨x,hx,add_comm t x⟩,h'⟩
  exact ⟨x,hx,hh _ (fun h => hb' (.inl h)),hh _ (fun h => hb' (.inr h))⟩

theorem certificate (A : Set C) (ha : Nearly A) (hp : 0 < price A) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ t : ℝ, 0 < t → t < δ →
      (∃ x ∈ A, x + turn t ∈ A) ∧ (∃ y ∈ A, y + turn t ∈ A ∧ y + turn (2*t) ∈ A) := by
  obtain ⟨K, hs, hc, hv⟩ := compact_inside A ha hp
  have h : Tendsto turn (𝓝 0) (𝓝 0) := by
    have h' : Continuous turn := AddCircle.continuous_mk' 1
    exact (show turn 0 = 0 from AddCircle.coe_zero _ ) ▸ h'.tendsto 0
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (h.eventually (progression K hc hv))
  refine ⟨min δ (1/2), by positivity, min_le_right _ _, fun t ht he => ?_⟩
  obtain ⟨y, hy, hy', hy''⟩ := hδ (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact lt_of_lt_of_le he (min_le_left _ _))
  refine ⟨⟨y,hs hy,hs hy'⟩, ⟨y,hs hy,hs hy',?_⟩⟩
  rw [two_mul, show turn (t + t) = turn t + turn t from AddCircle.coe_add _ _ _]
  exact hs hy''

/-- Rational translates covering the circle preclude price zero. -/
theorem vitali (V : Set C)
    (hcover : (⋃ q : ℚ, turn q +ᵥ V) = univ)
    (hsep : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → ∀ x ∈ V, x + turn q ∉ V) :
    ¬ Nearly V := by
  intro hv
  have hp : 0 < price V := by
    rw [price_eq]
    by_contra! h
    have hz : volume (⋃ q : ℚ, turn q +ᵥ V) = 0 :=
      measure_iUnion_null fun q => (measure_vadd _ _ _).trans (nonpos_iff_eq_zero.mp h)
    rw [hcover, UnitAddCircle.measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨δ,hd,hδ,ht⟩ := certificate V hv hp
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
  obtain ⟨x,hx,hy⟩ := (ht q hq hq').1
  exact hsep q hq (by linarith) x hx hy

end Arche.Lessons.Astra.ClaimsMeasure1.Distances
