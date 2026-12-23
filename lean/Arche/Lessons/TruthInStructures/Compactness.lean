import Mathlib

namespace Arche.Lessons.TruthInStructures.Compactness

open FirstOrder Language Theory Filter
universe u v
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory}

private theorem cones (s : Finset T) :
    ∀ᶠ i in Ultrafilter.of (atTop : Filter (Finset T)), s ⊆ i :=
  (eventually_atTop.2 ⟨s, fun _ h => h⟩).filter_mono (Ultrafilter.of_le _)

/-- logic.models.compactness.proof, steps 1 and 2. -/
theorem compact (h : T.IsFinitelySatisfiable) : T.IsSatisfiable := by
  let part := fun i : Finset T => i.map (Function.Embedding.subtype (· ∈ T))
  let M : Finset T → Type max u v := fun i => (h (part i) i.map_subtype_subset).some.Carrier
  let U := Ultrafilter.of (atTop : Filter (Finset T))
  have models : Filter.Product U M ⊨ T := by
    constructor
    intro φ hφ
    rw [Ultraproduct.sentence_realize]
    apply (cones ({⟨φ,hφ⟩} : Finset T)).mono
    intro i hi
    apply Theory.realize_sentence_of_mem (part i : L.Theory)
    exact Finset.mem_map.mpr ⟨⟨φ,hφ⟩, hi (Finset.mem_singleton_self _), rfl⟩
  exact ⟨ModelType.of T (Filter.Product U M)⟩

/-- logic.models.compactness.proof, step 3. -/
theorem consequence {φ : L.Sentence} (h : T ⊨ᵇ φ) :
    ∃ s : Finset L.Sentence, (s : L.Theory) ⊆ T ∧ (s : L.Theory) ⊨ᵇ φ := by
  classical
  have bad := mt compact ((models_iff_not_satisfiable φ).mp h)
  unfold IsFinitelySatisfiable at bad
  push Not at bad
  obtain ⟨s, hs, hn⟩ := bad
  refine ⟨s.erase φ.not, by simpa using hs, (models_iff_not_satisfiable φ).mpr ?_⟩
  exact fun m => hn (m.mono (by simp))

end Arche.Lessons.TruthInStructures.Compactness
