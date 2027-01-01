import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundVolume

/-! Select the first admissible squeeze and enlarge the span of lattice minimizers. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundThreshold

open Shared RoundBase RoundSqueeze RoundVolume Module Filter
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

private def admissible (T : OrthCoords n) : Set ℝ :=
  {t | ∀ z : ZVec n, z ≠ 0 → 1 ≤ lengthAt T (plane T) t (embedZ z)}

private theorem closed (T : OrthCoords n) : IsClosed (admissible T) := by
  have he : admissible T = ⋂ z : ZVec n, ⋂ _ : z ≠ 0,
      {t | 1 ≤ lengthAt T (plane T) t (embedZ z)} := by
    ext t
    simp [admissible]
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le continuous_const (lengthAt_continuous T (plane T) (embedZ z))

private theorem first (hn : 1 ≤ n) {T : OrthCoords n} (hl : Lower T)
    (hp : unitSpan T ≠ ⊤) :
    ∃ a t : ℝ, 0 < a ∧ a < t ∧ IsLeast (Set.Icc a 1 ∩ admissible T) t := by
  obtain ⟨a, ha, ha', z, hz, hs⟩ := short hn T (plane_ne_top hp)
  have hc : IsCompact (Set.Icc a 1 ∩ admissible T) :=
    isCompact_Icc.inter_right (closed T)
  have h1 : 1 ∈ admissible T := by
    intro u hu
    rw [lengthAt_one]
    exact hl u hu
  obtain ⟨t, ht⟩ := hc.exists_isLeast ⟨1, ⟨ha'.le, le_rfl⟩, h1⟩
  refine ⟨a, t, ha, ht.1.1.1.lt_of_ne ?_, ht⟩
  intro he
  subst t
  exact hs.not_ge (ht.1.2 z hz)

/-- Near an admissible positive parameter, all vectors except these finitely
many already satisfy the bound by monotonicity at half that parameter. -/
private def candidates (T : OrthCoords n) (t : ℝ) : Set (ZVec n) :=
  {z | z ≠ 0 ∧ lengthAt T (plane T) (t / 2) (embedZ z) < 1}

private theorem finite_candidates (T : OrthCoords n) {t : ℝ} (ht : 0 < t) :
    (candidates T t).Finite := by
  refine (finite_ball (newCoords T (plane T) (half_pos ht)) 1).subset ?_
  intro z hz
  change ‖squeeze (plane T) (t / 2) (T (embedZ z))‖ ≤ 1
  have h := hz.2
  rw [lengthAt] at h
  nlinarith [sq_nonneg (‖squeeze (plane T) (t / 2) (T (embedZ z))‖ - 1)]

private theorem contact {T : OrthCoords n} {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (ht : IsLeast (Set.Icc a 1 ∩ admissible T) t) :
    ∃ z ∈ candidates T t, lengthAt T (plane T) t (embedZ z) = 1 := by
  by_contra! h
  have hpos := ha.trans hat
  have hnear : ∀ᶠ s in 𝓝 t, ∀ z ∈ candidates T t, 1 < lengthAt T (plane T) s (embedZ z) := by
    apply (finite_candidates T hpos).eventually_all.mpr
    intro z hz
    exact ((lengthAt_continuous T (plane T) (embedZ z)).tendsto t).eventually_const_lt
      ((ht.1.2 z hz.1).lt_of_ne (Ne.symm (h z hz)))
  have ht' : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have hn := hnear.and ((eventually_gt_nhds hat).and
    (eventually_gt_nhds (half_lt_self hpos)))
  obtain ⟨s, hs, hc, hsa, hst⟩ := (ht'.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  apply hs.not_ge
  apply ht.2
  refine ⟨⟨hsa.le, hs.le.trans ht.1.1.2⟩, ?_⟩
  intro u hu
  by_cases hf : lengthAt T (plane T) (t / 2) (embedZ u) < 1
  · exact (hc u ⟨hu, hf⟩).le
  · exact (le_of_not_gt hf).trans
      (lengthAt_mono T (plane T) (embedZ u) (half_pos hpos).le hst.le)

/-- Steps 4–5. At first contact an additional lattice vector is a unit.
It lies outside the old span, on which the deformation acts identically. -/
theorem improve (hn : 1 ≤ n) {G : Subgroup (IntGL n)} {T : OrthCoords n}
    (hi : Invariant G T) (hl : Lower T) (hp : unitSpan T ≠ ⊤) :
    ∃ U : OrthCoords n, Invariant G U ∧ Lower U ∧ unitSpan T < unitSpan U := by
  obtain ⟨a, t, ha, hat, ht⟩ := first hn hl hp
  obtain ⟨z, hz, he⟩ := contact ha hat ht
  let U := newCoords T (plane T) (ha.trans hat)
  have heq (x : Vec n) : sqLen U x = lengthAt T (plane T) t x := rfl
  have hold : unitPoints T ⊆ unitPoints U := by
    intro x hx
    have hmem : x ∈ unitSpan T := Submodule.subset_span hx
    exact ⟨hx.1, (heq x).trans ((lengthAt_unitSpan hmem t).trans hx.2)⟩
  have hu : embedZ z ∈ unitSpan U :=
    Submodule.subset_span (show embedZ z ∈ unitPoints U from ⟨⟨z, rfl⟩, (heq _).trans he⟩)
  refine ⟨U, invariant_newCoords hi (ha.trans hat), ht.1.2,
    lt_of_le_of_ne (Submodule.span_mono hold) ?_⟩
  intro h
  have hmem : embedZ z ∈ unitSpan T := h.symm ▸ hu
  have hs := hz.2
  rw [lengthAt_unitSpan hmem] at hs
  exact hs.not_ge (hl z hz.1)

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundThreshold
