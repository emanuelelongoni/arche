import Mathlib

namespace Arche.Lessons.Coverings.Sheets
open Set Filter Topology
open scoped unitInterval
noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

abbrev Fiber (p : E → X) (x : X) := ↥(p ⁻¹' {x})

lemma nearby (hp : IsCoveringMap p) (x : X) :
    ∀ᶠ y in 𝓝 x, Nonempty (Fiber p x ≃ Fiber p y) := by
  obtain ⟨hd,U,hx,ho,hu,H,hH⟩ := hp x
  filter_upwards [ho.mem_nhds hx] with y hy
  have chart : IsEvenlyCovered p y (Fiber p x) := ⟨hd,U,hy,ho,hu,H,hH⟩
  exact ⟨chart.fiberHomeomorph.toEquiv⟩

/-- top.coverings.sheets.proof. The locus of equipotent fibres is clopen. -/
theorem sheets [ConnectedSpace X] (hp : IsCoveringMap p) (x y : X) :
    Nonempty (Fiber p x ≃ Fiber p y) := by
  let W := {z | Nonempty (Fiber p x ≃ Fiber p z)}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [nearby hp z] with w hw
    exact ⟨(Classical.choice hz).trans (Classical.choice hw)⟩
  have hc : IsOpen Wᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [nearby hp z] with w hw
    exact fun h => hz ⟨(Classical.choice h).trans (Classical.choice hw).symm⟩
  have h : W = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨x, ⟨Equiv.refl _⟩⟩
  change y ∈ W
  rw [h]
  exact mem_univ _
end
end Arche.Lessons.Coverings.Sheets
