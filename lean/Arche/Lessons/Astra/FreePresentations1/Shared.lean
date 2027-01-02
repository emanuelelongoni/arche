import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations2.Shared

namespace Arche.Lessons.Astra.FreePresentations1.Shared

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Subgroup
variable {X G : Type*} [Group G]

theorem raw (R : Set (Word X)) [Finite X] (fin : R.Finite)
    (size : R.ncard < Nat.card X)
    (lift : ∀ [Fintype X] [Fintype R] (r : R → FreeGroup X), Fintype.card R < Fintype.card X →
      ∃ f : PresentedGroup (Set.range r) →* Multiplicative ℤ, Function.Surjective f) :
    (∃ f : Pres R →* Multiplicative ℤ, Function.Surjective f) ∧
    Infinite (Pres R) ∧ (Nonempty (G ≃* Pres R) → Infinite G) := by
  classical
  let := Fintype.ofFinite X
  let := fin.fintype
  let r : R → FreeGroup X := fun w => FreeGroup.mk w.val
  have lt : Fintype.card R < Fintype.card X := by
    simpa [Set.ncard, Nat.card_eq_fintype_card] using size
  have eq : Set.range r = FreeGroup.mk '' R := by
    change Set.range (FreeGroup.mk ∘ (Subtype.val : R → Word X)) = _
    rw [Set.range_comp,Subtype.range_coe]
  have ex := lift r lt
  rw [eq] at ex
  obtain ⟨f,hf⟩ := ex
  have inf : Infinite (Pres R) := Infinite.of_surjective f hf
  exact ⟨⟨f,hf⟩,inf,fun ⟨e⟩ => Infinite.of_surjective e e.surjective⟩

end Arche.Lessons.Astra.FreePresentations1.Shared
