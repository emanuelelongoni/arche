import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared

namespace Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check01

open Subgroup Shared
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared (normaliserCard)

/-- In every simple group of order `60` there are six Sylow `5`-subgroups, and the normaliser of each
has ten elements; there are ten Sylow `3`-subgroups, and the normaliser of each has six. -/
theorem certificate (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    (Nat.card (Sylow 5 G) = 6 ∧
      ∀ P : Sylow 5 G, Nat.card (normalizer ((P : Subgroup G) : Set G)) = 10) ∧
    (Nat.card (Sylow 3 G) = 10 ∧
      ∀ P : Sylow 3 G, Nat.card (normalizer ((P : Subgroup G) : Set G)) = 6) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨⟨six hG, fun P => ?_⟩, ⟨ten hG, fun P => ?_⟩⟩
  · have h := normaliserCard P
    rw [six hG, hG] at h
    change 6 * Nat.card (normalizer ((P : Subgroup G) : Set G)) = 60 at h
    omega
  · have h := normaliserCard P
    rw [ten hG, hG] at h
    change 10 * Nat.card (normalizer ((P : Subgroup G) : Set G)) = 60 at h
    omega

end Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check01
