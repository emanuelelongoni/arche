import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check07
open DihedralGroup
set_option maxHeartbeats 2000000
abbrev S := DihedralGroup 5
def H : Finset S := {1, sr 0}
def allPerms : Finset S :=
  {r 0, r 1, r 2, r 3, r 4, sr 0, sr 1, sr 2, sr 3, sr 4}

lemma full : allPerms = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [DihedralGroup.card]
  decide

def translate (g : S) (A : Finset S) := A.image (g * ·)
def cosets := allPerms.image (fun g => translate g H)
def orbit (A : Finset S) := H.image (fun h => translate h A)
def orbits := cosets.image orbit

def C (i : ZMod 5) := translate (r i) H
def fixed := cosets.filter (fun A => ∀ h ∈ H, translate h A = A)

theorem certificate :
    allPerms = Finset.univ ∧ 1 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H) ∧
    cosets = {C 0, C 1, C 2, C 3, C 4} ∧ cosets.card = 5 ∧
    fixed = {H} ∧ fixed.card = 1 ∧ orbits = {{H}, {C 1, C 4}, {C 2, C 3}} ∧
    orbits.card = 3 ∧ orbits.sup Finset.card = 2 ∧
    (r 1 : S) * sr 0 * (r 1)⁻¹ ∉ H := by
  exact ⟨full, by decide⟩

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check07
