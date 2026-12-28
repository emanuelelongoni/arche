import Arche.Lessons.SurfaceWords.SurfaceList
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Classify
noncomputable section
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.Classification Arche.Lessons.SurfaceWords.Homology
open Arche.Lessons.SurfaceWords.NormalForm Arche.Lessons.SurfaceWords.SurfaceList

variable {α : Type} [DecidableEq α] (W : Word α)

theorem identify (hW : IsWord W) :
    (chi W = -1 → Nonempty (Surface W ≃ₜ Surface (crosscaps 3))) ∧
    (chi W = 0 → Nonempty (Surface W ≃ₜ Surface (S 1)) ∨
                 Nonempty (Surface W ≃ₜ Surface (crosscaps 2))) := by
  rcases normal_form W hW with es | ⟨g,hg,eg⟩ | ⟨k,hk,ek⟩
  · have eq := (invariant hW isWord_sphere (Classical.choice es)).1.trans values.1.1
    constructor <;> intro <;> omega
  · have e := Classical.choice eg
    have eq := (invariant hW (isWord_handles hg) e).1.trans (values.2.1 g hg).1
    constructor
    · intro; omega
    · intro h
      obtain rfl : g = 1 := by omega
      exact Or.inl ⟨e⟩
  · have e := Classical.choice ek
    have eq := (invariant hW (isWord_crosscaps hk) e).1.trans (values.2.2 k hk).1
    constructor
    · intro h
      obtain rfl : k = 3 := by omega
      exact ⟨e⟩
    · intro h
      obtain rfl : k = 2 := by omega
      exact Or.inr ⟨e⟩

/-- Consequences for word surfaces once the index equation is available. -/
theorem counts (hW : IsWord W) (p s q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (index : (p:ℤ) - s + q = chi W) :
    (Nonempty (Surface W ≃ₜ Surface (S 1)) → p = 2 → q = 1 → s = 3) ∧
    (p = 1 → q = 1 → s = 3 → Nonempty (Surface W ≃ₜ Surface (crosscaps 3))) ∧
    (p = 1 → q = 1 → s = 2 → Nonempty (Surface W ≃ₜ Surface (S 1)) ∨
      Nonempty (Surface W ≃ₜ Surface (crosscaps 2))) ∧
    (Nonempty (Surface W ≃ₜ Surface (crosscaps 1)) → 1 ≤ s) ∧
    (Nonempty (Surface W ≃ₜ Surface (S 0)) → s + 2 = p + q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨e⟩ _ _
    have := (invariant hW (isWord_S 1) e).1.trans (values_S 1).1
    omega
  · intro _ _ _
    exact (identify W hW).1 (by omega)
  · intro _ _ _
    exact (identify W hW).2 (by omega)
  · rintro ⟨e⟩
    have := (invariant hW (isWord_crosscaps le_rfl) e).1.trans (values.2.2 1 le_rfl).1
    omega
  · rintro ⟨e⟩
    have := (invariant hW (isWord_S 0) e).1.trans (values_S 0).1
    omega
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Classify
