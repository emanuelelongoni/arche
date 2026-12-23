import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Bijection

/-- top.infinity.bijection.proof -/
theorem inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (e : X ≃ Y) (he : Continuous e) :
    Continuous e.symm := by
  apply continuous_iff_isClosed.mpr
  intro C hC
  have compactC : IsCompact C := by
    classical
    apply isCompact_iff_finite_subcover.mpr
    intro ι U ho hc
    let V : Option ι → Set X := fun i => i.elim Cᶜ U
    have vo : ∀ i, IsOpen (V i)
      | none => hC.isOpen_compl
      | some i => ho i
    have vc : univ ⊆ ⋃ i, V i := by
      intro x _
      by_cases hx : x ∈ C
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
        exact mem_iUnion.mpr ⟨some i, hi⟩
      exact mem_iUnion.mpr ⟨none, hx⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V vo vc
    refine ⟨s.eraseNone, fun x hx => ?_⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    cases i with
    | none => exact False.elim (h hx)
    | some i => exact mem_iUnion₂.mpr ⟨i, by simpa using hi, h⟩
  have imageC : IsCompact (e '' C) := by
    apply isCompact_iff_finite_subcover.mpr
    intro ι U ho hc
    have cov : C ⊆ ⋃ i, e ⁻¹' U i := by
      rw [← preimage_iUnion]
      exact fun x hx => hc ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := compactC.elim_finite_subcover _ (fun i => (ho i).preimage he) cov
    refine ⟨s, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ e ⁻¹' (⋃ i ∈ s, U i)
    simpa only [preimage_iUnion] using hs hx
  rw [show e.symm ⁻¹' C = e '' C by ext; simp]
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U, V, _, vo, hu, hv, d⟩ := imageC.separation_of_notMem hy
  exact mem_of_superset (vo.mem_nhds hv) (fun _ hz h => Set.disjoint_left.mp d (hu h) hz)


end Arche.Lessons.CompactSpaces.Bijection
