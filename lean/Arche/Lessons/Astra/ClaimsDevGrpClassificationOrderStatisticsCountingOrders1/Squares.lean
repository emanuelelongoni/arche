import Arche.Lessons.PGroups.Order16Invariants

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Squares

open Arche.Lessons.PGroups.Order16Models Arche.Lessons.PGroups.Order16Invariants

/-- Count distinct values of the squaring map, including the identity. -/
noncomputable def squares (G : Type*) [Group G] := Nat.card (Set.range (fun x : G => x^2))

lemma transfer {G H : Type*} [Group G] [Group H] (e : G ≃* H) : squares G = squares H := by
  have he : e '' Set.range (fun x : G => x^2) = Set.range (fun y : H => y^2) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (map_pow e x 2).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective z
      exact ⟨x^2, ⟨x, rfl⟩, map_pow e x 2⟩
  rw [squares, squares, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← he,
    Set.ncard_image_of_injective _ e.injective]

private lemma countImage {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (s : G → G) (hs : ∀ x, x ^ 2 = s x) : squares G = (Finset.univ.image s).card := by
  rw [squares, show (fun x : G => x^2) = s from funext hs, Nat.card_coe_set_eq,
    ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem by4_ne : squares By4 ≠ squares TimesQ := by
  have a : squares By4 = 3 := by rw [countImage sqBy4 squaresBy4]; decide +kernel
  have b : squares TimesQ = 2 := by rw [countImage sqTimesQ squaresTimesQ]; decide +kernel
  rw [a, b]
  decide

theorem shear_ne : squares Shear ≠ squares Central := by
  have a : squares Shear = 3 := by rw [countImage sqShear squaresShear]; decide +kernel
  have b : squares Central = 2 := by rw [countImage sqCentral squaresCentral]; decide +kernel
  rw [a, b]
  decide

end Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Squares
