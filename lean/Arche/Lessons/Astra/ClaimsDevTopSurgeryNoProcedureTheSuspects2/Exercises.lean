import Mathlib

open scoped BigOperators

namespace Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Exercises

abbrev a : FreeGroup Bool := FreeGroup.of false
abbrev b : FreeGroup Bool := FreeGroup.of true

def crossed : FreeGroup Bool := a * b * b⁻¹

theorem which_word :
    IsConj crossed a ∧ ¬ IsConj crossed (a*b) ∧ ¬ IsConj crossed b ∧ ¬ IsConj crossed 1 := by
  have he : crossed = a := by
    unfold crossed
    group
  let left : FreeGroup Bool →* Multiplicative ℤ :=
    FreeGroup.lift fun j => if j then 1 else Multiplicative.ofAdd 1
  let right : FreeGroup Bool →* Multiplicative ℤ :=
    FreeGroup.lift fun j => if j then Multiplicative.ofAdd 1 else 1
  have one_ne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by decide
  rw [he]
  refine ⟨IsConj.refl _, ?_, ?_, ?_⟩
  · intro h
    apply one_ne
    simpa [right] using isConj_iff_eq.mp (right.map_isConj h)
  · intro h
    apply one_ne
    simpa [left] using (isConj_iff_eq.mp (left.map_isConj h)).symm
  · intro h
    apply one_ne
    simpa [left] using (isConj_iff_eq.mp (left.map_isConj h)).symm

def surgeryCount {n : ℕ} (laws : List (FreeGroup (Fin n))) : ℤ :=
  (2 - 2*(n : ℤ)) + ∑ _ : Fin (laws.length+n), (2 : ℤ)

theorem the_same_number (first other : List (FreeGroup (Fin 3)))
    (hf : first.length = 5) (ho : other.length = 5) :
    surgeryCount first = 12 ∧ surgeryCount other = 12 := by
  simp [surgeryCount, hf, ho]

end Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Exercises
