import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders
import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Smallest

open Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1
open Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

abbrev A5 := alternatingGroup (Fin 5)

/-- A nontrivial proper normal subgroup would make both factors small enough
for the solvability theorem, hence the entire group solvable. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 60 → ¬ Group.IsSolvable G →
      Nat.card G = 60 ∧ IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧ Nonempty (G ≃* A5)) ∧
    Nat.card A5 = 60 ∧ ¬ Group.IsSolvable A5 := by
  refine ⟨?_, ?_, (Symmetric.simple (n := 5) le_rfl).2⟩
  · intro G _ _ bound bad
    have size : Nat.card G = 60 :=
      bound.eq_or_lt.resolve_right (fun lt => bad (Orders.minimal G lt))
    have simple : IsSimpleGroup G := by
      apply Orders.minimalSimple bad
      intro H _ _ _ lt
      exact Orders.minimal H (lt.trans_eq size)
    exact ⟨size, simple, nonabelian size, indexFiveSubgroup G size⟩
  · rw [A5, nat_card_alternatingGroup, Nat.card_fin]
    rfl

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Smallest
