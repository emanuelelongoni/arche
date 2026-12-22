import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check01
set_option maxHeartbeats 2000000
abbrev S := Equiv.Perm (Fin 3)
def H : Finset S := {1, Equiv.swap 0 1}
def allPerms : Finset S :=
  {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹}

lemma full : allPerms = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

def translate (g : S) (A : Finset S) := A.image (g * ·)
def cosets := allPerms.image (fun g => translate g H)
def normalizing := allPerms.filter (fun g => H.image (fun h => g * h * g⁻¹) = H)

theorem certificate :
    allPerms = Finset.univ ∧ 1 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H) ∧
    cosets.card = 3 ∧ normalizing = H ∧ normalizing.card = 2 := by
  refine ⟨full, ?_, ?_, ?_⟩ <;> decide

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check01
