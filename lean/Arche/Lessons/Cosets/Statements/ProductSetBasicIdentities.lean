import Mathlib

namespace Arche.Lessons.Cosets.Statements.ProductSetBasicIdentities

open scoped Pointwise

/-- Source: grp.cosets.product-set-basic-identities. -/
theorem productSetBasicIdentities {G : Type*} [Group G] (S T U : Set G) (H : Subgroup G) :
    (S * T) * U = S * (T * U) ∧
    (S * T)⁻¹ = T⁻¹ * S⁻¹ ∧
    (H : Set G) * (H : Set G) = H ∧
    (H : Set G)⁻¹ = H :=
  ⟨mul_assoc S T U, mul_inv_rev S T, by simp, by simp⟩

end Arche.Lessons.Cosets.Statements.ProductSetBasicIdentities
