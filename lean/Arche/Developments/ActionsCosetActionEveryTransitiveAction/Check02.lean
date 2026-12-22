import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check02
theorem certificate {G : Type*} [Group G] (H : Subgroup G) (a x y g : G) :
    ((x : G ⧸ H) = ↑y → (↑(a*x) : G ⧸ H) = ↑(a*y)) ∧
    (g • (a : G ⧸ H) = ↑a ↔ a⁻¹ * g * a ∈ H) := by
  constructor
  · rw [QuotientGroup.eq, QuotientGroup.eq]
    simp
  · change (↑(g*a) : G ⧸ H) = ↑a ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check02
