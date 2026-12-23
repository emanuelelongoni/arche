import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.TychonoffChoice
universe u v

private abbrev twoBlocks (A : Type u) : TopologicalSpace (Option A) :=
  TopologicalSpace.induced Option.isSome inferInstance

private theorem factor (A : Type u) (h : Nonempty A) :
    let _ := twoBlocks A
    CompactSpace (Option A) ∧ IsClosed {x : Option A | x.isSome = true} := by
  let _ := twoBlocks A
  constructor
  · apply isCompact_univ_iff.mp
    apply isCompact_iff_finite_subcover.mpr
    intro J U ho cover
    obtain ⟨a⟩ := h
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover (mem_univ none))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover (mem_univ (some a)))
    classical
    refine ⟨{i,j}, fun x _ => ?_⟩
    cases x with
    | none => exact mem_iUnion₂.mpr ⟨i, by simp, hi⟩
    | some b =>
      refine mem_iUnion₂.mpr ⟨j, by simp, ?_⟩
      obtain ⟨V, _, hv⟩ := ho j
      rw [← hv] at hj ⊢
      exact hj
  · exact isClosed_induced_iff.mpr ⟨{true}, isClosed_singleton, rfl⟩

/-- top.compact.tychonoff-choice.proof. Kelley construction with none as the new point. -/
theorem kelley {I : Type v}
    (T : ∀ (Y : I → Type u) [∀ i, TopologicalSpace (Y i)],
      (∀ i, CompactSpace (Y i)) → CompactSpace (∀ i, Y i))
    (X : I → Type u) (h : ∀ i, Nonempty (X i)) : Nonempty (∀ i, X i) := by
  let Y := fun i => Option (X i)
  let _ : ∀ i, TopologicalSpace (Y i) := fun i => twoBlocks (X i)
  have hc := T Y fun i => (factor _ (h i)).1
  let C := fun i => {x : ∀ j, Y j | (x i).isSome = true}
  have closed (i : I) : IsClosed (C i) :=
    (factor _ (h i)).2.preimage (continuous_apply (A := Y) i)
  have finite (s : Finset I) : ∃ x, ∀ i ∈ s, x ∈ C i := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨a⟩ := h i
      refine ⟨Function.update x i (some a), ?_⟩
      intro j hj
      by_cases e : j = i
      · subst j
        simp [C]
      · simpa [C, e] using hx j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨x, hx⟩ := isCompact_univ.inter_iInter_nonempty C closed (fun s => by
    obtain ⟨x, hx⟩ := finite s
    exact ⟨x, trivial, mem_iInter₂.mpr hx⟩)
  exact ⟨fun i => (x i).get (mem_iInter.mp hx.2 i)⟩
end Arche.Lessons.CompactSpaces.TychonoffChoice
