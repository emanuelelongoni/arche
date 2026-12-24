import Mathlib
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Cosets.Statements.CommutatorPowers

open Arche.Lessons.Cosets.QuotientByCentre (centreCommutator centreCommutatorBasicIdentities centreCommutatorSecondPower centreCommutatorFirstPower)

open Subgroup

variable {G : Type*} [Group G]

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
