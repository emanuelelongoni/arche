import Mathlib

namespace Arche.Lessons.Astra.GrpLettersBoxesAndNails1

variable {n : ℕ}

def Good (F : Set (Finset (Fin n))) : Prop :=
  ∅ ∉ F ∧ Finset.univ ∈ F ∧ ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F

def eraseNails (A : Finset (Fin n)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i ∈ A then 1 else FreeGroup.of i

def fall (w : FreeGroup (Fin n)) : Set (Finset (Fin n)) :=
  {A | eraseNails A w = 1}

end Arche.Lessons.Astra.GrpLettersBoxesAndNails1

