import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Regions

variable {E : Type*} [DecidableEq E]
open Finset

theorem certificate (A B B' : Finset E) :
    (A ∩ B = A ∩ B' →
      (A ⊆ B ↔ A ⊆ B') ∧
      ((A ∩ B).Nonempty ↔ (A ∩ B').Nonempty) ∧
      (A ∩ B = ∅ ↔ A ∩ B' = ∅) ∧
      ((A ∩ B).card > (A \ B).card ↔ (A ∩ B').card > (A \ B').card)) ∧
    (B ⊆ A ↔ ¬ (B \ A).Nonempty) ∧
    (((B \ A).Nonempty ↔ (B' \ A).Nonempty) → (B ⊆ A ↔ B' ⊆ A)) := by
  have outside (S : Finset E) : S ⊆ A ↔ ¬ (S \ A).Nonempty := by
    simp
  refine ⟨fun h => ?_, outside B, fun h => (outside B).trans
    ((not_congr h).trans (outside B').symm)⟩
  have eq (x : E) (hx : x ∈ A) : x ∈ B ↔ x ∈ B' := by
    simpa [hx] using (show x ∈ A ∩ B ↔ x ∈ A ∩ B' by rw [h])
  have d : A \ B = A \ B' := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, eq x hx]
    · simp [hx]
  rw [h, d]
  exact ⟨⟨fun sub x hx => (eq x hx).mp (sub hx), fun sub x hx => (eq x hx).mpr (sub hx)⟩,
    Iff.rfl, Iff.rfl, Iff.rfl⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims1.Regions
