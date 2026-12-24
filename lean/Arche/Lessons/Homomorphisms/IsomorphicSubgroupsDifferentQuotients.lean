import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

namespace Arche.Lessons.Homomorphisms.IsomorphicSubgroupsDifferentQuotients

open AddSubgroup

-- grp.homs.false-iso-subgroups-iso-quotients.witness
theorem infiniteWitness :
    Nonempty (zmultiples (2 : ℤ) ≃+ zmultiples (3 : ℤ)) ∧
    Nat.card (ℤ ⧸ zmultiples (2 : ℤ)) = 2 ∧
    Nat.card (ℤ ⧸ zmultiples (3 : ℤ)) = 3 ∧
    IsEmpty ((ℤ ⧸ zmultiples (2 : ℤ)) ≃+ (ℤ ⧸ zmultiples (3 : ℤ))) := by
  have h (m : ℤ) : Nat.card (ℤ ⧸ zmultiples m) = m.natAbs := Int.index_zmultiples m
  refine ⟨⟨(zmultiplesEquivInt (show (2 : ℤ) ≠ 0 by decide)).trans
    (zmultiplesEquivInt (show (3 : ℤ) ≠ 0 by decide)).symm⟩, h 2, h 3, ⟨fun e => ?_⟩⟩
  have t := Nat.card_congr e.toEquiv
  rw [h, h] at t
  exact (by decide : (2 : ℤ).natAbs ≠ (3 : ℤ).natAbs) t

#print axioms infiniteWitness
end Arche.Lessons.Homomorphisms.IsomorphicSubgroupsDifferentQuotients
