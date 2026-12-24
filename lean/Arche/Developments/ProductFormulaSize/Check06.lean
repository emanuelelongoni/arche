import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaSize.Check06

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-06`.

For every group `G` and subgroups `H K` (no finiteness assumed beyond the stated cardinals):
1. `|H| = 6`, `|K| = 4`, `|H ∩ K| = 2` give `|HK| = 12`.
2. `|H| = 8`, `|K| = 6`, `|HK| = 24` give `|H ∩ K| = 2`.
3. `|H| = 5`, `|K| = 12` give `|H ∩ K| = 1` (it divides both, by Lagrange) and `|HK| = 60`.
-/

open Arche.Lessons.Cosets.SubgroupProducts

theorem row1 {G : Type*} [Group G] (H K : Subgroup G) (hH : Nat.card H = 6)
    (hK : Nat.card K = 4) (hI : Nat.card (H ⊓ K : Subgroup G) = 2) :
    ((H : Set G) * (K : Set G)).ncard = 12 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have h := (productCountByCosets H K).1
  rw [hH, hK, hI] at h
  omega

theorem row2 {G : Type*} [Group G] (H K : Subgroup G) (hH : Nat.card H = 8)
    (hK : Nat.card K = 6) (hP : ((H : Set G) * (K : Set G)).ncard = 24) :
    Nat.card (H ⊓ K : Subgroup G) = 2 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have h := (productCountByCosets H K).1
  rw [hH, hK, hP] at h
  omega

theorem row3 {G : Type*} [Group G] (H K : Subgroup G) (hH : Nat.card H = 5)
    (hK : Nat.card K = 12) :
    Nat.card (H ⊓ K : Subgroup G) = 1 ∧ ((H : Set G) * (K : Set G)).ncard = 60 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have d1 : Nat.card (H ⊓ K : Subgroup G) ∣ 5 := hH ▸ Subgroup.card_dvd_of_le inf_le_left
  have d2 : Nat.card (H ⊓ K : Subgroup G) ∣ 12 := hK ▸ Subgroup.card_dvd_of_le inf_le_right
  have d : Nat.card (H ⊓ K : Subgroup G) ∣ 1 := by
    have := Nat.dvd_gcd d1 d2
    simpa using this
  have h1 : Nat.card (H ⊓ K : Subgroup G) = 1 := Nat.dvd_one.mp d
  refine ⟨h1, ?_⟩
  have h := (productCountByCosets H K).1
  rw [hH, hK, h1] at h
  omega

theorem certificate :
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      Nat.card H = 6 → Nat.card K = 4 → Nat.card (H ⊓ K : Subgroup G) = 2 →
        ((H : Set G) * (K : Set G)).ncard = 12) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      Nat.card H = 8 → Nat.card K = 6 → ((H : Set G) * (K : Set G)).ncard = 24 →
        Nat.card (H ⊓ K : Subgroup G) = 2) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      Nat.card H = 5 → Nat.card K = 12 →
        Nat.card (H ⊓ K : Subgroup G) = 1 ∧ ((H : Set G) * (K : Set G)).ncard = 60) :=
  ⟨fun H K a b c => row1 H K a b c, fun H K a b c => row2 H K a b c,
    fun H K a b => row3 H K a b⟩

end Arche.Developments.ProductFormulaSize.Check06
