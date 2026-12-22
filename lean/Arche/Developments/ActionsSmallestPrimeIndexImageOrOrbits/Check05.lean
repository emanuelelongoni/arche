import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check05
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
def orbit (A : Finset S) := H.image (fun h => translate h A)
def orbits := cosets.image orbit

def A : Finset S := {Equiv.swap 0 2, finRotate 3}
def B : Finset S := {Equiv.swap 1 2, (finRotate 3)⁻¹}

theorem certificate :
    allPerms = Finset.univ ∧ 1 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H) ∧
    cosets = {H, A, B} ∧ cosets.card = 3 ∧ orbits = {{H}, {A, B}} ∧
    orbits.card = 2 ∧ orbits.sup Finset.card = 2 := by
  refine ⟨full, ?_, ?_, ?_⟩ <;> decide

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check05
