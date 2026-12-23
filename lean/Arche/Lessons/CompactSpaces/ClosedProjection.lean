import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.ClosedProjection
universe u
variable {X I : Type u}

@[instance_reducible] private def added (F : I → Set X) : TopologicalSpace (Option X) where
  IsOpen U := none ∈ U → ∃ t : Finset I, ∀ x, (∀ i ∈ t, x ∈ F i) → some x ∈ U
  isOpen_univ := fun _ => ⟨∅, fun _ _ => trivial⟩
  isOpen_inter := by
    classical
    intro U V hu hv h
    obtain ⟨s, hs⟩ := hu h.1
    obtain ⟨t, ht⟩ := hv h.2
    exact ⟨s ∪ t, fun x hx => ⟨hs x fun i hi => hx i (Finset.mem_union_left _ hi),
      ht x fun i hi => hx i (Finset.mem_union_right _ hi)⟩⟩
  isOpen_sUnion := by
    rintro S hS ⟨U, hu, hn⟩
    obtain ⟨t, ht⟩ := hS U hu hn
    exact ⟨t, fun x hx => ⟨U, hu, ht x hx⟩⟩

/-- top.compact.closed-projection.proof. Test the projection on the diagonal closure. -/
theorem criterion (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ (Y : Type u) [TopologicalSpace Y], IsClosedMap (Prod.snd : X × Y → Y) := by
  constructor
  · intro _ Y _
    exact isClosedMap_snd_of_compactSpace
  intro proj
  apply isCompact_univ_iff.mp
  apply isCompact_iff_finite_subfamily_closed.mpr
  intro J F hF empty
  by_contra bad
  have fip (t : Finset J) : ∃ x, ∀ i ∈ t, x ∈ F i := by
    by_contra! h
    apply bad
    refine ⟨t, Set.disjoint_left.mpr fun x _ hx => ?_⟩
    obtain ⟨i, hi, hn⟩ := h x
    exact hn (mem_iInter₂.mp hx i hi)
  let _ := added F
  have atInfinity : (none : Option X) ∈ closure (range some) := by
    apply mem_closure_iff.mpr
    intro U hu hn
    obtain ⟨t, ht⟩ := hu hn
    obtain ⟨x, hx⟩ := fip t
    exact ⟨some x, ht x hx, x, rfl⟩
  let D := closure (range (fun x : X => (x, some x)))
  have closed : IsClosed (Prod.snd '' D) := proj _ _ isClosed_closure
  have incl : range some ⊆ Prod.snd '' D := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, some x), subset_closure ⟨x, rfl⟩, rfl⟩
  obtain ⟨⟨x,y⟩, hx, hy⟩ := closure_minimal incl closed atInfinity
  change y = none at hy
  subst y
  apply Set.disjoint_left.mp empty (mem_univ x)
  apply mem_iInter.mpr
  intro i
  apply (hF i).closure_subset
  apply mem_closure_iff.mpr
  intro U hu hux
  let V : Set (Option X) := insert none (some '' F i)
  have hv : IsOpen V := by
    intro _
    exact ⟨{i}, fun z hz => Or.inr ⟨z, hz i (by simp), rfl⟩⟩
  obtain ⟨_, ⟨hz, hz'⟩, z, rfl⟩ := mem_closure_iff.mp hx _ (hu.prod hv)
    ⟨hux, Set.mem_insert _ _⟩
  exact ⟨z, hz, by simpa [V] using hz'⟩
end Arche.Lessons.CompactSpaces.ClosedProjection
