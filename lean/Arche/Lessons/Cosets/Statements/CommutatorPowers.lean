import Mathlib

namespace Arche.Lessons.Cosets.Statements.CommutatorPowers

open Subgroup

variable {G : Type*} [Group G]

private def centreCommutator (x y : G) : G := x * y * x⁻¹ * y⁻¹

private theorem centreCommutatorBasicIdentities (x y : G) :
    (centreCommutator x y = 1 ↔ x * y = y * x) ∧
    (centreCommutator x y)⁻¹ = centreCommutator y x ∧
    x * y * x⁻¹ = centreCommutator x y * y := by
  have asProduct : centreCommutator x y = (x*y) * (y*x)⁻¹ := by
    unfold centreCommutator
    group
  refine ⟨?_, ?_, ?_⟩
  · rw [asProduct, mul_inv_eq_one]
  · unfold centreCommutator
    group
  · unfold centreCommutator
    group

private theorem centreCommutatorSecondPower (x y : G) (comm : Commute (centreCommutator x y) y)
    (k : ℤ) : centreCommutator x (y ^ k) = (centreCommutator x y) ^ k := by
  let c := centreCommutator x y
  have conj := map_zpow (MulAut.conj x) y k
  change x * y ^ k * x⁻¹ = (x * y * x⁻¹) ^ k at conj
  have z := (centreCommutatorBasicIdentities x y).2.2
  rw [z, comm.mul_zpow] at conj
  change (x * y ^ k * x⁻¹) * (y ^ k)⁻¹ = c ^ k
  rw [conj, mul_inv_cancel_right]

private theorem centreCommutatorFirstPower (x y : G) (comm : Commute (centreCommutator x y) x)
    (k : ℤ) : centreCommutator (x ^ k) y = (centreCommutator x y) ^ k := by
  have swap := (centreCommutatorBasicIdentities x y).2.1
  have commuteSwapped : Commute (centreCommutator y x) x := swap ▸ comm.inv_left
  calc
    centreCommutator (x ^ k) y = (centreCommutator y (x ^ k))⁻¹ :=
      (centreCommutatorBasicIdentities y (x ^ k)).2.1.symm
    _ = ((centreCommutator y x) ^ k)⁻¹ := by rw [centreCommutatorSecondPower y x commuteSwapped]
    _ = _ := by rw [← swap, inv_zpow, inv_inv]

/-- Source: grp.cosets.commutator-powers. -/
theorem commutatorPowers (x y : G) :
    let c := x * y * x⁻¹ * y⁻¹
    (c = 1 ↔ x * y = y * x) ∧ c⁻¹ = y * x * y⁻¹ * x⁻¹ ∧
      x * y * x⁻¹ = c * y ∧
      (Commute c y → ∀ k : ℤ, x * y ^ k * x⁻¹ * (y ^ k)⁻¹ = c ^ k) ∧
      (Commute c x → ∀ k : ℤ, x ^ k * y * (x ^ k)⁻¹ * y⁻¹ = c ^ k) := by
  obtain ⟨eq, inv, conj⟩ := centreCommutatorBasicIdentities x y
  exact ⟨eq, inv, conj, centreCommutatorSecondPower x y, centreCommutatorFirstPower x y⟩

end Arche.Lessons.Cosets.Statements.CommutatorPowers
