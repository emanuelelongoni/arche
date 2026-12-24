import Arche.Lessons.PlaneFlows.Transversal

/-! Certificate of `ana.plane-flows.poincare-bendixson.proof`. The plane is `ℂ`. -/

open Set Filter Topology Metric
namespace Arche.Lessons.PlaneFlows.PoincareBendixson
open Transversal

variable {f : ℂ → ℂ} {U K : Set ℂ} {x : ℝ → ℂ}

/-- Part (a) of the lemma on sections: a solution on the line that comes close to an interior
point of a section passes through its interior at nearly the same time. -/
lemma hit (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p q e c : ℂ} (hs : IsSection f U p q e)
    (hc : c ∈ openSegment ℝ p q) :
    ∃ δ > 0, ∀ z, IsSol f U z univ → ∀ s, dist (z s) c < δ →
      ∃ t, |t - s| < 1 ∧ z t ∈ openSegment ℝ p q := by
  obtain ⟨p', q', hup, es, eo⟩ := hs.up
  rw [← eo] at hc
  obtain ⟨δ, hδ, H⟩ := near_section hU hf hup
    (hs.sub (es ▸ openSegment_subset_segment ℝ _ _ hc)) hc one_pos
  refine ⟨δ, hδ, fun z hz s hd => ?_⟩
  obtain ⟨t, u, ht, hu, u0, h1, -⟩ := H _ hd
  have e : z (t + s) = u t := (hz.shift (J := uIcc 0 t) s fun _ _ => trivial).eqOn hU hf hu
    isPreconnected_uIcc left_mem_uIcc (by simp [u0]) right_mem_uIcc
  exact ⟨t + s, by simpa using ht, by rw [e, ← eo]; exact h1⟩

/-- Step 1: every solution inside the limit set is a closed orbit. -/
lemma orbit_closed (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hx : IsSol f U x (Ici 0)) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (h0 : ∀ c ∈ omega x, f c ≠ 0)
    {z : ℝ → ℂ} (hz : IsSol f U z univ) (hzω : ∀ t, z t ∈ omega x) :
    ClosedOrbit f U (range z) := by
  obtain ⟨⟨-, cω, -, sω, -⟩, -⟩ := LimitSets.limitSets hU hf hK hKU hx hxK
  obtain ⟨⟨⟨c, hc⟩, -, -, sz, -⟩, -⟩ := LimitSets.limitSets hU hf cω (sω.trans hKU)
    (hz.mono (subset_univ _)) fun t _ => hzω t
  obtain ⟨p, q, e, hs, hcs⟩ := (transversal hU hf).1 c (hKU (sω (sz hc))) (h0 c (sz hc))
  obtain ⟨δ, hδ, H⟩ := hit hU hf hs hcs
  have large (S : ℝ) : ∃ t, S < t ∧ z t ∈ openSegment ℝ p q := by
    obtain ⟨s, h1, h2⟩ := LimitSets.mem_omega.1 hc δ hδ (S + 1)
    obtain ⟨t, h3, h4⟩ := H z hz s h2
    exact ⟨t, by linarith [(abs_lt.1 h3).1], h4⟩
  obtain ⟨t₁, -, a₁⟩ := large 0
  obtain ⟨t₂, h12, a₂⟩ := large t₁
  have e' : z t₁ = z t₂ := ((transversal hU hf).2 p q e hs).2.2 x hx ⟨hzω _, a₁⟩ ⟨hzω _, a₂⟩
  rw [← image_univ]
  exact hz.closedOrbit hU hf ordConnected_univ trivial trivial h12 e' (h0 _ (hzω _))

/-- `ana.plane-flows.poincare-bendixson.proof`: both claims. -/
theorem poincareBendixson (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    (∀ (x : ℝ → ℂ) (K : Set ℂ), IsSol f U x (Ici 0) → IsCompact K → K ⊆ U →
      (∀ t, 0 ≤ t → x t ∈ K) → (∀ c ∈ omega x, ¬ Equilibrium f U c) →
      ClosedOrbit f U (omega x)) ∧
    (∀ K : Set ℂ, K.Nonempty → IsCompact K → PosInvariant f U K →
      (∀ c ∈ K, ¬ Equilibrium f U c) → ∃ γ ⊆ K, ClosedOrbit f U γ) := by
  have first : ∀ (x : ℝ → ℂ) (K : Set ℂ), IsSol f U x (Ici 0) → IsCompact K → K ⊆ U →
      (∀ t, 0 ≤ t → x t ∈ K) → (∀ c ∈ omega x, ¬ Equilibrium f U c) →
      ClosedOrbit f U (omega x) := by
    intro x K hx hK hKU hxK hne
    obtain ⟨⟨⟨y, hy⟩, cω, conn, sω, -⟩, -, inv⟩ := LimitSets.limitSets hU hf hK hKU hx hxK
    have h0 : ∀ c ∈ omega x, f c ≠ 0 := fun c hc e => hne c hc ⟨hKU (sω hc), e⟩
    obtain ⟨z, hz, rfl, hzω⟩ := inv y hy
    have hγ := orbit_closed hU hf hK hKU hx hxK h0 hz hzω
    -- Step 2
    suffices e : omega x = range z by rw [e]; exact hγ
    refine Subset.antisymm ?_ (by rintro _ ⟨t, rfl⟩; exact hzω t)
    have cγ : IsClosed (range z) := by
      obtain ⟨w, hw, per, nc, e⟩ := hγ
      obtain ⟨P, -, -, -, e'⟩ := hw.period hU hf per nc
      rw [e, e']
      exact (isCompact_Icc.image_of_continuousOn (hw.continuousOn.mono (subset_univ _))).isClosed
    have opn : ∀ c ∈ range z, ∃ δ > 0, ∀ w ∈ omega x, dist w c < δ → w ∈ range z := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨p, q, e, hs, hcs⟩ := (transversal hU hf).1 _ (hz s trivial).1 (h0 _ (hzω s))
      obtain ⟨δ, hδ, H⟩ := hit hU hf hs hcs
      refine ⟨δ, hδ, fun w hw hd => ?_⟩
      obtain ⟨u, hu, rfl, huω⟩ := inv w hw
      obtain ⟨t, -, ht⟩ := H u hu 0 hd
      have e' : u t = z s := ((transversal hU hf).2 p q e hs).2.2 x hx ⟨huω t, ht⟩ ⟨hzω s, hcs⟩
      refine ⟨s - t, ?_⟩
      have := (hz.shift (J := univ) (s - t) fun _ _ => trivial).eqOn hU hf hu isPreconnected_univ
        (mem_univ t) (by simpa using e'.symm) (mem_univ 0)
      simpa using this
    choose! δ hδ hδω using opn
    intro w hw
    by_contra hn
    obtain ⟨c, hc, h1, h2⟩ := conn.isPreconnected (⋃ c ∈ range z, ball c (δ c)) (range z)ᶜ
      (isOpen_biUnion fun _ _ => isOpen_ball) cγ.isOpen_compl
      (fun c hc => by
        by_cases h : c ∈ range z
        · exact .inl (mem_biUnion h (mem_ball_self (hδ c h)))
        · exact .inr h)
      ⟨_, hy, mem_biUnion (mem_range_self 0) (mem_ball_self (hδ _ (mem_range_self 0)))⟩
      ⟨w, hw, hn⟩
    obtain ⟨c', hc', hd⟩ := mem_iUnion₂.1 h1
    exact h2 (hδω c' hc' c hc hd)
  refine ⟨first, fun K ⟨y, hy⟩ hK hinv hne => ?_⟩
  -- Step 3
  obtain ⟨x, hx, -, hxK⟩ := hinv.2 y hy
  have sω := (LimitSets.limitSets hU hf hK hinv.1 hx hxK).1.2.2.2.1
  exact ⟨omega x, sω, first x K hx hK hinv.1 hxK fun c hc => hne c (sω hc)⟩

end Arche.Lessons.PlaneFlows.PoincareBendixson
