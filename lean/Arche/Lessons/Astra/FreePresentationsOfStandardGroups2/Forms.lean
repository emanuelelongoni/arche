import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Descending
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Once
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Positive

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Forms

open Descending Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric Equiv

lemma covers (n : ℕ) : Function.Surjective (normal n n) := by
  intro g
  obtain ⟨w,hw,rfl⟩ := Positive.positive n g
  exact forms (fun h => Once.once h) le_rfl w hw

/-- With n generators the model permutes n+1 points. A Code records one
zero-based stopping index per descending run, including its empty case. -/
theorem certificate (n : ℕ) :
    (∃ e : W n ≃* Perm (Fin (n+1)), ∀ i, e (PresentedGroup.of i) = adjacent i) ∧
    Nat.card (W n) = (n+1).factorial ∧ Nat.card (Code n) = (n+1).factorial ∧
    ∀ g : W n, ∃! z : Code n, normal n n z = g := by
  have fin := (count n).1
  have : Finite (W n) := Finite.of_surjective _ (covers n)
  have upper := Nat.card_le_card_of_surjective _ (covers n)
  rw [(count n).2] at upper
  have bij := (onto n).bijective_of_nat_card_le (by rw [Nat.card_perm,Nat.card_fin]; exact upper)
  have eq := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [Nat.card_perm,Nat.card_fin] at eq
  have unique := (covers n).bijective_of_nat_card_le (by rw [(count n).2,eq])
  refine ⟨⟨MulEquiv.ofBijective _ bij,fun i => toPerm_gen i⟩,eq,(count n).2,fun g => ?_⟩
  obtain ⟨z,h⟩ := unique.2 g
  exact ⟨z,h,fun _ e => unique.1 (e.trans h.symm)⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Forms
